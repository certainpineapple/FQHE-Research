"""Re-run joint_boot tests with the bounded memory backend."""
import verify_gate as wrapper
wrapper.install()
import joint_boot as b


def initial_fusion_ranks():
    """Ranks before the mixed descent, including the exceptional six-particle cases."""
    import mix as b
    def rank(M):
        n=M.rank()
        assert b.rank(M)==n
        return n
    def initial():
        for i,targets in [
            (6,[(2,2),(8,7),(13,12)]),(7,[(6,6)]),(8,[(6,6),(23,23)]),
            (9,[(2,2),(18,18),(51,51)]),(10,[(6,6),(24,24),(81,81),(195,195)])]:
            for excess,expected in enumerate(targets):
                A=b.joint(i,excess,0)
                B=b.joint(i,excess,1)
                ranks=rank(A),rank(B)
                print('pure',i,b.base(i)+excess,*ranks,flush=True)
                assert ranks==expected
                if i==6 and excess==2:
                    R=rank(b.stack(B,b.fmpz_mat(b.singlepart(i,excess,0,None))))
                    print('with total derivative',R)
                    assert R==13
            b.cleanup()
        for i,targets in [(6,[2]),(7,[6]),(8,[6,24]),(9,[2,18])]:
            for excess,expected in enumerate(targets):
                A=b.joint(i+3,excess,1)
                B=b.joint(i+3,excess,2)
                ranks=rank(A),rank(B)
                print('one center',i,b.base(i+3)+excess-4*i,*ranks,flush=True)
                assert ranks==(expected,expected)
            b.cleanup()
        assert rank(b.joint(13,0,2))==rank(b.joint(13,0,3))==6
        print('two centers',7,b.base(13)-56-12,6,6)
    initial()


def three_then_four():
    """JK15. Derive the three-center bound independently of any four-center input."""
    t = b.Tower()
    assert t.mk(5,2,8,4,0,1,1,'5',40).dim == 6
    assert t.mk(3,3,1,2,0,1,1,'3',35).dim == 12
    assert t.mk(4,3,4,3,0,1,1,'4',36).dim == 8
    assert t.mk(5,3,8,4,0,1,1,'5',40).dim == 0
    # Only after the analytical exclusion of orders 0 and -2 at j=4.
    assert t.mk(1,4,-2,-2,0,0,1,'1',6).dim == 2
    assert t.mk(2,4,-1,1,0,1,1,'2',12).dim == 6
    assert t.mk(3,4,1,2,0,1,1,'3',35).dim == 10
    assert t.mk(4,4,4,3,0,1,1,'4',36).dim == 4
    assert t.mk(5,4,8,4,0,1,1,'5',40).dim == 0


if __name__ == '__main__':
    initial_fusion_ranks()
    three_then_four()
    print('JK15: three-center inputs precede the conditional four-center test.')
    b.test()
