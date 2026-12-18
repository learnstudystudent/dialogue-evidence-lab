# 两份候选解释在什么情况下能被区分

输入是两套精确仿射无环方程。两侧字段名一致，基线和拓扑次序可以不同。指定一组被观察字段，比较进行同一绝对覆盖后的结果。此处并不推断哪一侧符合真实用户。

- [Affine.lean](Affine.lean) 和 [RecoverAffine.lean](RecoverAffine.lean) 从截距及斜率刻画响应，证明一般赋值与二水平试验的判据。
- [Supports.lean](Supports.lean) 对向下封闭的字段集合给出等价判据。单调非负整数价格下判定预算内是否存在区分试验。极小试验与极小证书按集合相同。
- [Focused.lean](Focused.lean) 在证书集上构造可分的取值。起点基线不同或第一条边不同分别处理。
- [DirectAffine.lean](DirectAffine.lean) 连接原始局部方程，证明解唯一及直接方程版本。
- [RealAffine.lean](RealAffine.lean) 给出实数实例。

[程序](../../engine/separator.py)支持非负有理数的可加价格。程序本身未抽取自 Lean。算法的独立检查见[验证程序](../../phase3/validate.py)。当两份解释共享同一个已知原始图且只差持久固定表时，可以用[更简短的识别判据](../provenance/README.md)。

在项目根目录运行以下命令，补上指向本机 Lean 与 Mathlib 的参数即可重验实数实例。

~~~powershell
python -B -X utf8 formal/check_all.py --only separator --lean-bin $leanBin --mathlib-path $mathlibPathFile
~~~

[全项目重放日志](../../reports/phase3/lean_all.txt)
