# 原始文件核验记录

在排名前记录。最初访问[官网所列 NLP 链接](https://nlp.stanford.edu/data/coqa/coqa-dev-v1.0.json)时连接超时，改从[斯坦福计算机系下载服务器](https://downloads.cs.stanford.edu/nlp/data/coqa/coqa-dev-v1.0.json)获取同名文件。正文为 9,090,845 字节，SHA-256 为 dfa367a9733ce53222918d0231d9b3bedc2b8ee831a2845f62dfc70701f2540a，均与 [EleutherAI 保留的原官网 URL 对应校验记录](https://huggingface.co/datasets/EleutherAI/coqa/blob/main/dataset_infos.json)相符。脚本只接受这个摘要的文件。

文件含 500 个对话，五个公开领域各 100 个；story 精确去重后 499 篇。7,983 个原始轮次、23,949 个追加回答与问题的 turn_id 一一对应。原始回答有 66 个 unknown，追加回答中有 248 个 unknown。其中原始 1 条、追加 2 条即使标 unknown 也有正坐标依据，仍按协议先剔除 unknown。其余原始 7,917 条及追加 23,701 条均可按 span_start 含起点、span_end 不含终点逐字符验证 span_text。故使用原始半开区间，不需要推断坐标、修补或更换语料。

每轮完整提供三组额外回答和依据。严格口径将核对原回答和三条额外回答的规范化文本以及所有高亮句组，宽口径仅核对原回答。额外字段只用于评分和核验。由于有一篇正文对应多个对话，在预设的对话重抽之外，另按正文去重后的篇章整簇重抽检查主区间。
