"""Primera bajada en red prescrita por dos paridades de longitud 18."""
import argparse

from control_aislamiento_quinto import exponente
from control_regreso_total import exigir, paso, hojas
from reloj_terminales import recorrido, F

DERECHA = '011101000000000001101'
IZQUIERDA = '011110100101001100'


def clase(d):
    R = d-3
    M = 3**exponente(d-1)
    b = 2**(R+21)
    u = -5113563*pow(3, -R-7, 2**21) % 2**21
    p = M*((2**R*u-21)*pow(81*M, -1, b) % b)
    return p, b*M


def trayectoria(a, palabra):
    valores = [a]
    for bit in palabra:
        exigir(a % 2 == int(bit), palabra)
        a = paso(a)
        valores.append(a)
    return valores


def verificar(p, d, completo=True, mostrar_borde=False):
    R = d-3
    x = 81*p+20
    q = (9*p-3)//16
    A = 9*q+2
    exigir(0 < q < p and q % 8 == 5 and q % 9 == 6, d)
    exigir(p % 8 == 3 and p % 3**exponente(d-1) == 0, d)
    exigir(16*(A+1) == x+1 and (x+1)%2**(R+1) == 2**R, d)
    y = trayectoria(3**R*((x+1)//2**R)-1, DERECHA)
    z = trayectoria(3**(R-4)*((A+1)//2**(R-4))-1, IZQUIERDA)
    a = y[17]
    exigir(y[18] == z[18] and a % 16 == 11 and a % 27 == 22, d)
    exigir(z[14] % 16 == 3 and F(z[14]) % 4 == 1, d)
    exigir(a == (3*(z[14]//2)+1)//4 and y[21] % 27 == 20, d)
    s, t, b = 54*p+13, y[1], (8*a-5)//9
    exigir(F(t)%4 == 3 and (t+1)%16 == 8 and (d < 178 or min(t, a, b) > s), d)
    exigir(hojas(a) == {a} and a in hojas(y[3]) and a in hojas(z[7]), d)
    if d < 178 and mostrar_borde:
        print("borde", d, int(b < s), int(a < s))
    if completo:
        exigir(trayectoria(x, '1'*R)[-1] == y[0], d)
        exigir(trayectoria(A, '1'*(R-4))[-1] == z[0], d)
        exigir(recorrido(x, d-1)[0] == [s,t], d)
        exigir(recorrido(x, d)[0] == [s,t,b,a], d)
        exigir(a in recorrido(A, R)[0] and a not in recorrido(A, R-1)[0], d)
    return y[21]


def contar(h, d):
    a, k = clase(d)
    p = 2**h+(a-2**h)%k
    n = (2**(h+1)-1-p)//k+1
    if h>=200000 and 178<=d<=h//5:
        exigir(n**100>=2**(3*h), d)
    if n:
        for j in {0,n-1}:
            verificar(p+k*j, d, d<=1000 and h<=10000, True)
    print('clase', h, d, k.bit_length(), n.bit_length(), min(n,2), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fechas', type=int, nargs='+', required=True)
    parser.add_argument('--alturas', type=int, nargs='+', required=True)
    args = parser.parse_args()
    exigir(min(args.fechas)>=10 and min(args.alturas)>=1000, args)
    for d in args.fechas:
        contar(clase(d)[1].bit_length()+4, d)
    for h in args.alturas:
        contar(h, h//5)
