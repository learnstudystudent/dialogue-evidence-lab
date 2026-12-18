"""Check the command-line adapter against all three closed-world examples."""
from inspect_pair import DEMO, inspect


def verify():
    tested=0
    for data,expected in [
        (DEMO,("10/21","4/5")),
        ({**DEMO,"minimum":2},("10/21","10/21")),
        ({**DEMO,"sizes":[1,2],"degrees":[1,2]},("4/5","4/5")),
        (dict(a=[1,None],b=[None,1],cutoff=1,metric="complete"),("-1","1")),
        (dict(a=[1,None],b=[None,1],cutoff=1,metric="complete",minimum=2),("0","0")),
        (dict(a=[None],b=[1]),("-1","-1")),
        (dict(a=[None],b=[None]),("0","0")),
        (dict(a=[2,1],b=[1,2],sizes=[2],degrees=[1,1]),("0","0")),
        (dict(a=[2,1],b=[1,2],sizes=[1,1],degrees=[1,1]),("0","0"))]:
        out=inspect(data)
        assert tuple(out[k]["difference"] for k in ("minimum","maximum"))==expected
        tested+=1
    errors=0
    for bad in [None,[],{},dict(a=[],b=[]),dict(a=[1],b=[1,1]),dict(c=[1]),
                *[{**DEMO,**change} for change in [
                dict(item="x"),dict(items=["x","x"]),dict(minimum=3),dict(degrees=[1,1]),
                dict(cutoff=True),dict(a=[1,False]),dict(metric="other"),
                dict(sizes=[2],degrees=[1,2]),dict(minimum=1,sizes=[2],degrees=[1,1]),
                dict(b=[0,1]),dict(a=[1.05,1]),dict(a=[-1,1])]],
                dict(a=[1,2,3],b=[3,2,1],sizes=[3,3,1],degrees=[3,3,1])]:
        try:
            inspect(bad)
        except ValueError:
            errors+=1
        else:
            raise AssertionError(bad)
    print("PASS",tested,"valid examples,",errors,"rejected inputs")


if __name__=="__main__":
    verify()
