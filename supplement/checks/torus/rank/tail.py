import high,small,high7,small7,plus
import numpy as np
for d in [7,8]:
 high.high(d);small.solve(d)
 assert np.load(f'klow{d}.npy').shape[1]==0
high7.high(8);small7.solve(8);plus.extra(8)
import six_direct
