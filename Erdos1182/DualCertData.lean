namespace Erdos1182

/-- Binary space-partition certificate tree with pure integer encoding:
u_i = u_i_num / 32, c_i = c_i_num / 128, lam = lam_num / 128, mid = midNum / midDen. -/
inductive CertTree : Type
  | prune : CertTree
  | leaf (u0 u1 u2 u3 u4 c0 c1 c2 c3 c4 : Nat) (lam : Int) : CertTree
  | split (axis : Fin 5) (midNum midDen : Nat) (left right : CertTree) : CertTree

def certTree : CertTree :=
(CertTree.split 1 103 512
  (CertTree.split 2 103 512
    (CertTree.split 3 103 512
      (CertTree.split 0 77 256
        (CertTree.split 1 103 1024
          CertTree.prune
          (CertTree.leaf 32 20 34 36 19 46 27 18 18 18 (1711)))
        (CertTree.split 1 103 1024
          (CertTree.leaf 32 18 44 36 17 69 10 20 20 10 (1504))
          (CertTree.split 2 103 1024
            (CertTree.split 3 103 1024
              (CertTree.leaf 32 29 53 63 29 64 27 9 9 18 (1452))
              (CertTree.split 4 103 1024
                (CertTree.leaf 32 22 35 46 17 60 26 9 26 9 (1550))
                (CertTree.split 0 45 128
                  (CertTree.leaf 32 25 38 44 18 50 23 8 23 23 (1615))
                  (CertTree.leaf 32 25 41 46 19 55 22 7 22 22 (1576)))))
            (CertTree.split 3 103 1024
              (CertTree.split 4 103 1024
                (CertTree.leaf 32 18 39 38 22 60 26 26 9 9 (1578))
                (CertTree.split 0 45 128
                  (CertTree.leaf 32 22 42 37 25 50 23 23 8 23 (1596))
                  (CertTree.leaf 32 22 45 39 25 55 22 22 7 22 (1568))))
              (CertTree.split 4 103 1024
                (CertTree.leaf 32 16 32 31 15 53 23 23 23 8 (1693))
                (CertTree.leaf 32 18 35 31 16 47 20 20 20 20 (1738)))))))
      (CertTree.split 0 309 1024
        (CertTree.split 1 103 1024
          (CertTree.leaf 32 12 29 22 9 46 9 18 46 9 (1866))
          (CertTree.split 2 103 1024
            (CertTree.split 4 103 1024
              (CertTree.leaf 32 17 24 32 10 43 26 9 43 9 (1933))
              (CertTree.split 0 515 2048
                (CertTree.leaf 32 19 26 32 11 36 24 8 36 24 (1872))
                (CertTree.leaf 32 19 27 33 11 40 22 7 37 22 (1864))))
            (CertTree.split 4 103 1024
              (CertTree.leaf 32 12 24 22 9 38 23 23 38 8 (2030))
              (CertTree.split 0 515 2048
                (CertTree.leaf 32 14 25 21 10 32 21 21 32 21 (2114))
                (CertTree.leaf 32 14 27 23 11 36 20 20 33 20 (1985))))))
        (CertTree.split 1 103 1024
          (CertTree.split 2 103 1024
            (CertTree.leaf 32 16 32 31 9 56 8 8 48 8 (1712))
            (CertTree.leaf 32 12 31 22 9 50 7 21 43 7 (1767)))
          (CertTree.split 2 103 1024
            (CertTree.split 3 309 1024
              (CertTree.split 4 103 1024
                (CertTree.leaf 32 19 29 37 12 53 23 8 38 8 (1728))
                (CertTree.leaf 32 20 31 37 13 47 20 7 34 20 (1682)))
              (CertTree.leaf 32 17 26 32 9 45 19 6 45 13 (1923)))
            (CertTree.split 3 309 1024
              (CertTree.leaf 32 15 29 27 12 45 19 19 32 13 (1798))
              (CertTree.split 4 103 1024
                (CertTree.leaf 32 13 26 24 9 43 18 18 43 6 (1949))
                (CertTree.leaf 32 14 27 24 9 39 17 17 39 17 (1946))))))))
    (CertTree.split 3 103 512
      (CertTree.split 0 309 1024
        (CertTree.split 1 103 1024
          (CertTree.leaf 32 11 29 15 12 46 9 46 18 9 (2006))
          (CertTree.split 3 103 1024
            (CertTree.leaf 32 14 29 21 18 40 24 40 8 16 (1829))
            (CertTree.split 4 103 1024
              (CertTree.split 0 515 2048
                (CertTree.leaf 32 11 24 17 11 36 24 36 24 8 (2023))
                (CertTree.leaf 32 12 26 18 12 40 22 37 22 7 (1903)))
              (CertTree.leaf 32 13 27 18 13 34 20 34 20 20 (2000)))))
        (CertTree.split 1 103 1024
          (CertTree.leaf 32 12 32 17 14 53 8 45 15 8 (1859))
          (CertTree.split 2 309 1024
            (CertTree.split 3 103 1024
              (CertTree.leaf 32 16 35 26 20 50 21 36 7 14 (1648))
              (CertTree.leaf 32 14 30 22 14 45 19 32 19 13 (1808)))
            (CertTree.leaf 32 12 29 17 15 43 18 43 12 12 (1933)))))
      (CertTree.split 0 309 1024
        (CertTree.split 1 103 1024
          (CertTree.split 0 515 2048
            CertTree.prune
            (CertTree.leaf 32 10 27 13 9 40 7 37 37 7 (2118)))
          (CertTree.split 4 103 1024
            (CertTree.split 0 515 2048
              (CertTree.leaf 32 10 22 15 9 33 22 33 33 7 (2173))
              (CertTree.leaf 32 11 24 16 9 36 20 33 33 7 (2045)))
            (CertTree.split 0 515 2048
              (CertTree.leaf 32 12 24 16 10 30 20 30 30 20 (2192))
              (CertTree.split 1 309 2048
                (CertTree.leaf 32 11 26 15 10 34 16 31 31 16 (2080))
                (CertTree.leaf 32 12 24 17 10 32 20 29 29 17 (2165))))))
        (CertTree.split 1 103 1024
          (CertTree.split 2 309 1024
            (CertTree.leaf 32 10 29 16 9 45 6 32 38 6 (1930))
            (CertTree.leaf 32 9 27 12 9 41 6 41 35 6 (2184)))
          (CertTree.split 2 309 1024
            (CertTree.split 3 309 1024
              (CertTree.split 4 103 1024
                (CertTree.leaf 32 12 27 20 11 43 18 30 30 6 (1846))
                (CertTree.leaf 32 13 28 20 11 39 17 28 28 17 (1939)))
              (CertTree.leaf 32 11 26 18 9 37 16 27 37 11 (2022)))
            (CertTree.leaf 32 10 25 14 9 36 15 36 31 10 (2107)))))))
  (CertTree.split 2 103 512
    (CertTree.split 3 103 512
      (CertTree.split 4 103 512
        (CertTree.split 0 309 1024
          (CertTree.split 2 103 1024
            (CertTree.leaf 32 30 34 55 28 43 43 9 17 17 (1461))
            (CertTree.split 3 103 1024
              (CertTree.split 4 103 1024
                (CertTree.leaf 32 20 30 41 25 43 43 26 9 9 (1611))
                (CertTree.leaf 32 27 37 43 33 38 38 23 8 23 (1299)))
              (CertTree.split 4 103 1024
                (CertTree.split 0 515 2048
                  (CertTree.leaf 32 16 23 29 14 36 36 24 24 8 (1927))
                  (CertTree.leaf 32 17 25 33 16 40 37 22 22 7 (1838)))
                (CertTree.leaf 32 21 27 33 19 34 34 20 20 20 (1850)))))
          (CertTree.split 1 309 1024
            (CertTree.split 2 103 1024
              (CertTree.split 3 103 1024
                (CertTree.split 4 103 1024
                  (CertTree.leaf 32 28 44 78 32 60 43 9 9 9 (1455))
                  (CertTree.split 0 721 2048
                    (CertTree.leaf 32 36 53 67 40 50 39 8 8 23 (1166))
                    (CertTree.split 1 515 2048
                      (CertTree.leaf 32 34 56 68 37 56 34 8 8 23 (1274))
                      (CertTree.split 2 103 2048
                        (CertTree.leaf 32 39 59 79 43 55 40 4 7 22 (1120))
                        (CertTree.split 3 103 2048
                          (CertTree.leaf 32 34 57 71 43 53 39 11 4 21 (1079))
                          (CertTree.leaf 32 31 45 60 33 51 37 10 10 20 (1366)))))))
                (CertTree.split 4 103 1024
                  (CertTree.leaf 32 24 32 52 20 53 38 8 23 8 (1560))
                  (CertTree.leaf 32 29 36 51 24 47 34 7 20 20 (1480))))
              (CertTree.split 3 103 1024
                (CertTree.split 4 103 1024
                  (CertTree.split 0 721 2048
                    (CertTree.leaf 32 20 35 45 25 50 39 23 8 8 (1625))
                    (CertTree.split 1 515 2048
                      (CertTree.leaf 32 20 38 46 24 56 34 23 8 8 (1579))
                      (CertTree.split 2 309 2048
                        (CertTree.leaf 32 22 38 56 27 55 40 18 7 7 (1567))
                        (CertTree.split 3 103 2048
                          (CertTree.leaf 32 20 37 48 28 53 39 25 4 7 (1522))
                          (CertTree.leaf 32 19 33 42 22 51 37 24 10 7 (1654))))))
                  (CertTree.split 0 721 2048
                    (CertTree.leaf 32 26 40 45 31 45 35 21 7 21 (1371))
                    (CertTree.split 1 515 2048
                      (CertTree.leaf 32 24 43 45 29 51 30 20 7 20 (1469))
                      (CertTree.leaf 32 26 42 49 32 48 35 19 6 19 (1364)))))
                (CertTree.split 4 103 1024
                  (CertTree.leaf 32 18 29 37 17 47 34 20 20 7 (1716))
                  (CertTree.leaf 32 21 32 37 19 43 30 18 18 18 (1729)))))
            (CertTree.split 2 103 1024
              (CertTree.split 3 103 1024
                (CertTree.split 4 103 1024
                  (CertTree.split 0 721 2048
                    (CertTree.leaf 32 29 40 83 37 52 52 8 8 8 (1322))
                    (CertTree.split 1 721 2048
                      (CertTree.leaf 32 29 42 86 35 56 49 8 8 8 (1362))
                      (CertTree.split 2 103 2048
                        (CertTree.leaf 32 32 44 101 41 55 55 4 7 7 (1246))
                        (CertTree.split 3 103 2048
                          (CertTree.split 4 103 2048
                            (CertTree.leaf 32 26 41 101 39 55 55 11 4 4 (1292))
                            (CertTree.split 0 1545 4096
                              (CertTree.leaf 32 30 46 88 44 52 52 11 4 11 (1073))
                              (CertTree.split 1 1545 4096
                                (CertTree.leaf 32 30 47 90 43 54 50 10 3 10 (1105))
                                (CertTree.split 2 309 4096
                                  (CertTree.leaf 32 32 49 98 47 53 53 9 3 10 (1017))
                                  (CertTree.split 3 103 4096
                                    (CertTree.leaf 32 30 48 94 48 52 52 12 2 10 (981))
                                    (CertTree.leaf 32 29 43 81 40 51 51 11 5 10 (1164)))))))
                          (CertTree.leaf 32 27 36 72 32 51 51 10 10 7 (1461))))))
                  (CertTree.split 0 721 2048
                    (CertTree.split 2 103 2048
                      (CertTree.leaf 32 41 57 79 49 48 48 4 7 22 (970))
                      (CertTree.leaf 32 35 48 67 43 45 45 10 7 21 (1061)))
                    (CertTree.split 1 721 2048
                      (CertTree.split 2 103 2048
                        (CertTree.split 3 103 2048
                          (CertTree.split 4 309 2048
                            (CertTree.leaf 32 40 65 97 52 55 48 4 4 18 (907))
                            (CertTree.split 0 1545 4096
                              (CertTree.leaf 32 44 72 86 54 51 46 4 4 25 (825))
                              (CertTree.leaf 32 44 72 88 53 53 44 3 3 24 (845))))
                          (CertTree.leaf 32 38 51 75 41 51 44 3 10 20 (1168)))
                        (CertTree.split 3 103 2048
                          (CertTree.leaf 32 35 56 75 47 51 44 10 3 20 (992))
                          (CertTree.leaf 32 32 44 64 36 48 42 10 10 19 (1279))))
                      (CertTree.split 2 103 2048
                        (CertTree.split 3 103 2048
                          (CertTree.split 4 309 2048
                            (CertTree.split 0 1545 4096
                              (CertTree.leaf 32 40 63 99 55 52 52 4 4 18 (867))
                              (CertTree.split 1 1545 4096
                                (CertTree.leaf 32 40 64 101 54 54 50 3 3 17 (878))
                                (CertTree.split 2 103 4096
                                  (CertTree.leaf 32 42 67 108 58 53 53 2 3 17 (910))
                                  (CertTree.split 3 103 4096
                                    (CertTree.leaf 32 39 66 104 58 52 52 5 2 17 (787))
                                    (CertTree.leaf 32 38 56 91 50 51 51 5 5 16 (960))))))
                            (CertTree.split 0 1545 4096
                              (CertTree.leaf 32 44 71 88 57 49 49 3 3 24 (799))
                              (CertTree.split 1 1545 4096
                                (CertTree.leaf 32 44 71 90 56 51 48 3 3 23 (796))
                                (CertTree.split 2 103 4096
                                  (CertTree.split 3 103 4096
                                    (CertTree.split 4 721 4096
                                      (CertTree.split 0 3193 8192
                                        (CertTree.leaf 32 46 81 104 62 51 51 2 2 22 (753))
                                        (CertTree.split 1 3193 8192
                                          (CertTree.leaf 32 46 81 106 62 52 51 2 2 22 (735))
                                          (CertTree.split 2 103 8192
                                            (CertTree.leaf 32 47 84 109 63 52 52 1 2 21 (826))
                                            (CertTree.leaf 32 45 78 103 62 51 51 2 2 21 (772)))))
                                      (CertTree.leaf 32 47 85 99 62 50 50 2 2 24 (720)))
                                    (CertTree.leaf 32 45 69 91 56 50 50 2 5 22 (891)))
                                  (CertTree.leaf 32 42 67 88 56 49 49 5 3 22 (798))))))
                          (CertTree.leaf 32 39 50 78 45 48 48 3 10 19 (1133)))
                        (CertTree.split 3 103 2048
                          (CertTree.split 4 309 2048
                            (CertTree.split 0 1545 4096
                              (CertTree.leaf 32 34 52 80 49 49 49 10 3 17 (955))
                              (CertTree.split 1 1545 4096
                                (CertTree.leaf 32 34 53 82 47 51 48 10 3 16 (977))
                                (CertTree.split 2 309 4096
                                  (CertTree.leaf 32 36 55 88 51 50 50 8 3 16 (900))
                                  (CertTree.leaf 32 33 51 80 48 49 49 11 3 16 (964)))))
                            (CertTree.leaf 32 38 58 75 51 47 47 9 3 22 (864)))
                          (CertTree.leaf 32 34 44 67 40 46 46 9 9 18 (1162)))))))
                (CertTree.leaf 32 29 32 57 26 45 45 6 19 13 (1546)))
              (CertTree.split 3 103 1024
                (CertTree.split 4 103 1024
                  (CertTree.split 0 721 2048
                    (CertTree.split 2 309 2048
                      (CertTree.leaf 32 23 34 59 30 48 48 18 7 7 (1485))
                      (CertTree.split 3 103 2048
                        (CertTree.leaf 32 21 34 50 31 46 46 25 4 7 (1396))
                        (CertTree.leaf 32 20 30 43 24 44 44 24 10 7 (1684))))
                    (CertTree.split 1 721 2048
                      (CertTree.split 2 309 2048
                        (CertTree.split 3 103 2048
                          (CertTree.split 4 103 2048
                            (CertTree.leaf 32 22 39 69 32 55 48 18 4 4 (1455))
                            (CertTree.leaf 32 25 42 66 36 52 45 17 3 10 (1271)))
                          (CertTree.leaf 32 23 34 56 26 51 44 17 10 7 (1583)))
                        (CertTree.split 3 103 2048
                          (CertTree.leaf 32 21 36 53 30 51 44 24 3 7 (1435))
                          (CertTree.leaf 32 20 32 46 24 48 42 22 10 6 (1655))))
                      (CertTree.split 2 309 2048
                        (CertTree.split 3 103 2048
                          (CertTree.split 4 103 2048
                            (CertTree.split 0 1545 4096
                              (CertTree.leaf 32 23 37 73 34 52 52 18 4 4 (1370))
                              (CertTree.split 1 1545 4096
                                (CertTree.leaf 32 23 38 74 34 54 50 17 3 3 (1424))
                                (CertTree.split 2 515 4096
                                  (CertTree.leaf 32 24 39 83 36 53 53 15 3 3 (1363))
                                  (CertTree.split 3 103 4096
                                    (CertTree.split 4 103 4096
                                      (CertTree.leaf 32 22 38 78 36 53 53 19 2 2 (1376))
                                      (CertTree.split 0 3193 8192
                                        (CertTree.leaf 32 23 39 75 38 51 51 19 2 5 (1253))
                                        (CertTree.split 1 3193 8192
                                          (CertTree.leaf 32 23 40 76 37 52 51 18 2 5 (1264))
                                          (CertTree.split 2 1133 8192
                                            (CertTree.leaf 32 24 40 80 39 52 52 17 2 5 (1211))
                                            (CertTree.split 3 103 8192
                                              (CertTree.leaf 32 23 40 77 39 52 52 19 1 5 (1202))
                                              (CertTree.leaf 32 23 38 72 36 51 51 19 2 5 (1293)))))))
                                    (CertTree.leaf 32 22 35 68 32 51 51 18 5 3 (1508))))))
                            (CertTree.split 0 1545 4096
                              (CertTree.leaf 32 26 41 69 39 49 49 17 3 10 (1181))
                              (CertTree.split 1 1545 4096
                                (CertTree.leaf 32 26 42 70 38 51 48 16 3 10 (1200))
                                (CertTree.split 2 515 4096
                                  (CertTree.split 3 103 4096
                                    (CertTree.leaf 32 28 45 82 44 51 51 15 2 10 (1034))
                                    (CertTree.leaf 32 27 40 73 38 50 50 14 5 10 (1217)))
                                  (CertTree.split 3 103 4096
                                    (CertTree.leaf 32 26 42 73 42 50 50 18 2 10 (1096))
                                    (CertTree.leaf 32 25 39 66 36 48 48 17 5 9 (1279)))))))
                          (CertTree.leaf 32 24 33 60 28 48 48 16 10 6 (1558)))
                        (CertTree.split 3 103 2048
                          (CertTree.split 4 103 2048
                            (CertTree.split 0 1545 4096
                              (CertTree.split 2 721 4096
                                (CertTree.leaf 32 21 35 60 31 49 49 22 3 3 (1472))
                                (CertTree.leaf 32 20 33 52 29 48 48 25 3 3 (1520)))
                              (CertTree.split 1 1545 4096
                                (CertTree.split 2 721 4096
                                  (CertTree.split 3 103 4096
                                    (CertTree.leaf 32 21 37 64 33 52 49 22 2 3 (1413))
                                    (CertTree.leaf 32 21 35 58 29 51 48 21 5 3 (1559)))
                                  (CertTree.leaf 32 20 34 54 29 50 47 24 3 3 (1536)))
                                (CertTree.split 2 721 4096
                                  (CertTree.split 3 103 4096
                                    (CertTree.split 4 103 4096
                                      (CertTree.split 0 3193 8192
                                        (CertTree.leaf 32 21 36 66 33 51 51 22 2 2 (1425))
                                        (CertTree.split 1 3193 8192
                                          (CertTree.leaf 32 21 36 67 33 52 51 22 2 2 (1440))
                                          (CertTree.split 2 1339 8192
                                            (CertTree.leaf 32 21 37 71 34 52 52 21 2 2 (1418))
                                            (CertTree.split 3 103 8192
                                              (CertTree.split 4 103 8192
                                                (CertTree.leaf 32 20 36 68 34 52 52 22 1 1 (1499))
                                                (CertTree.split 0 6489 16384
                                                  (CertTree.leaf 32 21 37 67 35 51 51 22 1 2 (1378))
                                                  (CertTree.split 1 6489 16384
                                                    (CertTree.leaf 32 21 37 68 35 52 51 22 1 2 (1386))
                                                    (CertTree.split 2 2781 16384
                                                      (CertTree.split 3 103 16384
                                                        (CertTree.leaf 32 21 38 71 36 52 52 22 1 2 (1351))
                                                        (CertTree.leaf 32 21 37 69 35 51 51 21 1 2 (1398)))
                                                      (CertTree.leaf 32 21 37 67 35 51 51 22 1 2 (1377))))))
                                              (CertTree.leaf 32 21 35 64 32 51 51 22 2 2 (1466))))))
                                      (CertTree.split 0 3193 8192
                                        (CertTree.leaf 32 22 37 65 35 50 50 21 2 5 (1294))
                                        (CertTree.split 1 3193 8192
                                          (CertTree.leaf 32 22 38 66 35 51 49 21 2 5 (1299))
                                          (CertTree.split 2 1339 8192
                                            (CertTree.leaf 32 23 38 70 36 51 51 20 2 5 (1251))
                                            (CertTree.leaf 32 22 37 65 35 50 50 21 2 5 (1289))))))
                                    (CertTree.leaf 32 21 34 60 30 50 50 21 5 3 (1537)))
                                  (CertTree.split 3 103 4096
                                    (CertTree.split 4 103 4096
                                      (CertTree.split 0 3193 8192
                                        (CertTree.leaf 32 20 34 58 31 50 50 25 2 2 (1478))
                                        (CertTree.split 1 3193 8192
                                          (CertTree.leaf 32 20 35 58 31 51 49 24 2 2 (1481))
                                          (CertTree.split 2 1545 8192
                                            (CertTree.split 3 103 8192
                                              (CertTree.split 4 103 8192
                                                (CertTree.split 0 6489 16384
                                                  (CertTree.leaf 32 20 35 63 33 51 51 24 1 1 (1505))
                                                  (CertTree.split 1 6489 16384
                                                    (CertTree.leaf 32 20 36 63 33 52 51 24 1 1 (1502))
                                                    (CertTree.split 2 2987 16384
                                                      (CertTree.split 3 103 16384
                                                        (CertTree.split 4 103 16384
                                                          CertTree.prune
                                                          (CertTree.split 0 13081 32768
                                                            CertTree.prune
                                                            (CertTree.split 1 13081 32768
                                                              (CertTree.leaf 32 20 36 66 34 52 51 23 1 1 (1486))
                                                              (CertTree.split 2 5871 32768
                                                                (CertTree.leaf 32 20 36 67 34 52 52 23 1 1 (1484))
                                                                (CertTree.leaf 32 20 36 66 34 52 52 23 1 1 (1482))))))
                                                        (CertTree.leaf 32 20 35 64 33 51 51 23 1 1 (1524)))
                                                      (CertTree.split 3 103 16384
                                                        (CertTree.leaf 32 20 36 64 33 51 51 24 1 1 (1481))
                                                        (CertTree.leaf 32 20 35 62 32 51 51 24 1 1 (1528))))))
                                                (CertTree.split 0 6489 16384
                                                  (CertTree.leaf 32 20 36 63 34 51 51 23 1 2 (1423))
                                                  (CertTree.split 1 6489 16384
                                                    (CertTree.leaf 32 20 36 63 34 51 50 23 1 2 (1431))
                                                    (CertTree.split 2 2987 16384
                                                      (CertTree.leaf 32 21 36 65 34 51 51 23 1 2 (1389))
                                                      (CertTree.leaf 32 20 36 63 34 51 51 24 1 2 (1422))))))
                                              (CertTree.leaf 32 20 34 60 31 50 50 23 2 2 (1511)))
                                            (CertTree.split 3 103 8192
                                              (CertTree.leaf 32 20 35 59 32 50 50 25 1 2 (1429))
                                              (CertTree.leaf 32 19 34 57 30 50 50 24 2 2 (1547))))))
                                      (CertTree.split 0 3193 8192
                                        (CertTree.leaf 32 21 36 57 33 49 49 24 2 5 (1329))
                                        (CertTree.split 1 3193 8192
                                          (CertTree.leaf 32 21 36 58 33 50 48 24 2 5 (1343))
                                          (CertTree.split 2 1545 8192
                                            (CertTree.leaf 32 21 36 61 34 49 49 23 2 5 (1331))
                                            (CertTree.leaf 32 21 36 57 33 49 49 24 2 5 (1326))))))
                                    (CertTree.leaf 32 20 33 54 29 48 48 23 5 3 (1564))))))
                            (CertTree.split 0 1545 4096
                              (CertTree.leaf 32 23 37 55 34 46 46 22 3 10 (1275))
                              (CertTree.split 1 1545 4096
                                (CertTree.leaf 32 23 38 56 34 48 45 22 3 9 (1302))
                                (CertTree.split 2 721 4096
                                  (CertTree.split 3 103 4096
                                    (CertTree.leaf 32 25 40 65 39 48 48 20 2 9 (1139))
                                    (CertTree.leaf 32 24 37 59 34 47 47 20 5 9 (1306)))
                                  (CertTree.leaf 32 23 37 55 34 47 47 23 3 9 (1274))))))
                          (CertTree.leaf 32 21 31 49 26 46 46 21 9 6 (1633))))))
                  (CertTree.split 0 721 2048
                    (CertTree.leaf 32 28 40 51 36 42 42 19 6 19 (1222))
                    (CertTree.split 1 721 2048
                      (CertTree.split 2 309 2048
                        (CertTree.leaf 32 29 44 58 37 47 41 16 6 19 (1228))
                        (CertTree.leaf 32 26 39 48 33 45 39 21 6 18 (1310)))
                      (CertTree.split 2 309 2048
                        (CertTree.split 3 103 2048
                          (CertTree.split 4 309 2048
                            (CertTree.leaf 32 30 45 67 43 47 47 16 3 16 (1041))
                            (CertTree.leaf 32 33 50 64 46 45 45 15 3 21 (970)))
                          (CertTree.leaf 32 29 40 58 35 44 44 15 9 17 (1279)))
                        (CertTree.leaf 32 27 39 52 36 43 43 20 6 17 (1227))))))
                (CertTree.leaf 32 22 29 43 21 41 41 17 17 12 (1698))))))
        (CertTree.split 0 309 1024
          (CertTree.split 2 103 1024
            (CertTree.split 3 103 1024
              (CertTree.split 0 515 2048
                CertTree.prune
                (CertTree.leaf 32 46 63 59 46 40 37 7 7 37 (946)))
              (CertTree.leaf 32 39 40 47 32 34 34 7 20 34 (1288)))
            (CertTree.leaf 32 31 38 39 32 32 32 19 13 32 (1362)))
          (CertTree.split 1 309 1024
            (CertTree.split 2 103 1024
              (CertTree.split 3 103 1024
                (CertTree.split 0 721 2048
                  (CertTree.split 1 515 2048
                    (CertTree.leaf 32 42 62 61 42 48 33 7 7 33 (1084))
                    (CertTree.leaf 32 44 64 62 46 44 37 7 7 34 (974)))
                  (CertTree.split 1 515 2048
                    (CertTree.split 2 103 2048
                      (CertTree.leaf 32 45 71 69 43 53 32 4 7 32 (1011))
                      (CertTree.leaf 32 36 58 57 38 51 30 10 7 30 (1210)))
                    (CertTree.split 2 103 2048
                      (CertTree.split 3 103 2048
                        (CertTree.split 4 515 2048
                          (CertTree.leaf 32 47 81 77 51 52 38 3 3 31 (877))
                          (CertTree.leaf 32 50 87 73 51 49 36 3 3 36 (852)))
                        (CertTree.leaf 32 45 63 66 43 48 35 3 10 32 (981)))
                      (CertTree.leaf 32 40 59 60 42 47 34 9 6 31 (1067)))))
                (CertTree.leaf 32 35 42 50 29 43 30 6 18 30 (1273)))
              (CertTree.split 3 103 1024
                (CertTree.leaf 32 32 48 45 36 43 30 18 6 30 (1225))
                (CertTree.leaf 32 25 36 38 23 39 28 17 17 28 (1688))))
            (CertTree.split 2 103 1024
              (CertTree.split 3 103 1024
                (CertTree.split 4 309 1024
                  (CertTree.split 0 721 2048
                    (CertTree.leaf 32 45 63 65 50 42 42 6 6 32 (886))
                    (CertTree.split 1 721 2048
                      (CertTree.split 2 103 2048
                        (CertTree.split 3 103 2048
                          (CertTree.split 4 515 2048
                            (CertTree.leaf 32 47 79 80 54 49 43 3 3 30 (803))
                            (CertTree.leaf 32 50 85 75 54 47 41 3 3 34 (782)))
                          (CertTree.leaf 32 46 63 68 46 46 40 3 9 30 (954)))
                        (CertTree.leaf 32 41 59 63 46 45 39 9 6 30 (977)))
                      (CertTree.split 2 103 2048
                        (CertTree.split 3 103 2048
                          (CertTree.split 4 515 2048
                            (CertTree.split 0 1545 4096
                              (CertTree.leaf 32 48 78 81 57 46 46 3 3 29 (730))
                              (CertTree.split 1 1545 4096
                                (CertTree.leaf 32 47 78 83 56 48 45 3 3 28 (764))
                                (CertTree.leaf 32 47 77 84 58 47 47 3 3 27 (736))))
                            (CertTree.leaf 32 50 83 78 57 45 45 3 3 33 (716)))
                          (CertTree.leaf 32 46 62 70 49 44 44 3 9 29 (933)))
                        (CertTree.leaf 32 41 58 65 49 43 43 9 6 28 (924)))))
                  (CertTree.split 0 721 2048
                    (CertTree.leaf 32 49 70 61 50 39 39 6 6 39 (847))
                    (CertTree.leaf 32 49 73 63 50 41 38 5 5 38 (853))))
                (CertTree.leaf 32 42 47 54 38 37 37 5 16 32 (1153)))
              (CertTree.leaf 32 35 44 47 38 36 36 15 10 31 (1183))))))
      (CertTree.split 4 103 512
        (CertTree.split 0 309 1024
          (CertTree.split 2 103 1024
            (CertTree.split 4 103 1024
              (CertTree.leaf 32 20 22 36 12 38 38 8 38 8 (1804))
              (CertTree.leaf 32 23 24 37 14 34 34 7 34 20 (1786)))
            (CertTree.leaf 32 16 21 27 11 32 32 19 32 13 (2075)))
          (CertTree.split 1 309 1024
            (CertTree.split 2 103 1024
              (CertTree.split 3 309 1024
                (CertTree.leaf 32 22 27 41 15 45 32 6 32 13 (1707))
                (CertTree.leaf 32 19 24 35 11 41 29 6 41 12 (1806)))
              (CertTree.split 3 309 1024
                (CertTree.leaf 32 17 26 31 13 41 29 17 29 12 (1828))
                (CertTree.leaf 32 15 23 27 10 37 27 16 37 11 (2016))))
            (CertTree.split 2 103 1024
              (CertTree.leaf 32 23 24 41 15 39 39 6 33 11 (1691))
              (CertTree.leaf 32 18 23 33 13 36 36 15 31 10 (1972)))))
        (CertTree.split 0 309 1024
          (CertTree.leaf 32 24 25 33 16 29 29 12 29 29 (1853))
          (CertTree.leaf 32 25 28 36 17 33 28 9 28 28 (1758)))))
    (CertTree.split 3 103 512
      (CertTree.split 4 103 512
        (CertTree.split 0 309 1024
          (CertTree.split 3 103 1024
            (CertTree.split 4 103 1024
              (CertTree.split 0 515 2048
                CertTree.prune
                (CertTree.leaf 32 15 27 27 20 40 37 37 7 7 (1831)))
              (CertTree.leaf 32 20 30 29 26 34 34 34 7 20 (1589)))
            (CertTree.split 4 103 1024
              (CertTree.split 0 515 2048
                (CertTree.leaf 32 13 22 21 12 33 33 33 22 7 (2060))
                (CertTree.leaf 32 13 24 22 14 36 33 33 20 7 (1978)))
              (CertTree.leaf 32 16 24 23 16 30 30 30 18 18 (2050))))
          (CertTree.split 1 309 1024
            (CertTree.split 2 309 1024
              (CertTree.split 3 103 1024
                (CertTree.split 4 103 1024
                  (CertTree.split 0 721 2048
                    (CertTree.leaf 32 16 30 29 20 45 35 35 7 7 (1730))
                    (CertTree.leaf 32 16 32 32 21 49 33 33 7 7 (1690)))
                  (CertTree.leaf 32 20 34 32 25 43 30 30 6 18 (1564)))
                (CertTree.split 4 103 1024
                  (CertTree.leaf 32 14 27 26 15 43 30 30 18 6 (1839))
                  (CertTree.leaf 32 17 29 27 17 39 28 28 17 17 (1845))))
              (CertTree.split 3 103 1024
                (CertTree.leaf 32 14 29 22 19 41 29 41 6 12 (1791))
                (CertTree.leaf 32 13 26 19 14 37 27 37 16 11 (1927))))
            (CertTree.split 2 309 1024
              (CertTree.split 3 103 1024
                (CertTree.split 4 103 1024
                  (CertTree.split 0 721 2048
                    (CertTree.split 2 515 2048
                      (CertTree.split 3 103 2048
                        (CertTree.leaf 32 18 31 40 27 44 44 30 3 7 (1525))
                        (CertTree.leaf 32 18 28 35 22 42 42 29 10 6 (1762)))
                      (CertTree.leaf 32 16 28 31 22 41 41 34 6 6 (1741)))
                    (CertTree.split 1 721 2048
                      (CertTree.split 2 515 2048
                        (CertTree.split 3 103 2048
                          (CertTree.leaf 32 19 33 42 27 48 42 29 3 6 (1534))
                          (CertTree.leaf 32 18 30 38 22 46 40 27 9 6 (1715)))
                        (CertTree.leaf 32 16 30 33 22 45 39 33 6 6 (1741)))
                      (CertTree.split 2 515 2048
                        (CertTree.split 3 103 2048
                          (CertTree.split 4 103 2048
                            (CertTree.split 0 1545 4096
                              (CertTree.leaf 32 18 31 44 27 46 46 29 3 3 (1604))
                              (CertTree.split 1 1545 4096
                                (CertTree.leaf 32 18 32 45 27 48 45 28 3 3 (1616))
                                (CertTree.split 2 927 4096
                                  (CertTree.split 3 103 4096
                                    (CertTree.split 4 103 4096
                                      (CertTree.split 0 3193 8192
                                        (CertTree.leaf 32 19 33 51 29 49 49 27 2 2 (1527))
                                        (CertTree.split 1 3193 8192
                                          (CertTree.leaf 32 19 33 51 29 50 48 27 2 2 (1541))
                                          (CertTree.split 2 1751 8192
                                            (CertTree.leaf 32 19 34 54 30 49 49 26 2 2 (1513))
                                            (CertTree.leaf 32 19 33 51 30 49 49 27 2 2 (1512)))))
                                      (CertTree.leaf 32 20 34 52 32 48 48 26 2 5 (1374)))
                                    (CertTree.leaf 32 19 32 48 27 47 47 26 5 3 (1608)))
                                  (CertTree.leaf 32 18 31 45 27 47 47 29 3 3 (1600)))))
                            (CertTree.leaf 32 21 34 46 31 45 45 27 3 9 (1358)))
                          (CertTree.leaf 32 19 29 41 24 44 44 26 9 6 (1697)))
                        (CertTree.split 3 103 2048
                          (CertTree.leaf 32 18 30 37 26 44 44 32 3 6 (1540))
                          CertTree.prune))))
                  (CertTree.split 0 721 2048
                    (CertTree.leaf 32 22 33 36 29 38 38 29 6 17 (1409))
                    (CertTree.leaf 32 22 34 39 30 41 38 27 5 16 (1412))))
                (CertTree.leaf 32 17 26 31 18 37 37 27 16 11 (1873)))
              (CertTree.split 3 103 1024
                (CertTree.split 4 103 1024
                  (CertTree.split 0 721 2048
                    (CertTree.leaf 32 15 26 25 20 39 39 39 6 6 (1808))
                    (CertTree.leaf 32 15 27 26 20 41 38 38 5 5 (1807)))
                  CertTree.prune)
                CertTree.prune))))
        (CertTree.split 0 309 1024
          (CertTree.leaf 32 24 31 29 26 29 29 29 12 29 (1627))
          (CertTree.leaf 32 24 34 30 27 33 28 28 9 28 (1574))))
      (CertTree.split 4 103 512
        (CertTree.split 0 309 1024
          (CertTree.split 4 103 1024
            (CertTree.leaf 32 12 20 18 10 30 30 30 30 6 (2200))
            (CertTree.leaf 32 13 21 19 11 28 28 28 28 17 (2255)))
          (CertTree.leaf 32 13 22 20 11 33 28 28 28 9 (2110)))
        CertTree.prune))))

end Erdos1182
