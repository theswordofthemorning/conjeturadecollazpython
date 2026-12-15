"""Cuatro progresiones sin intercambio ordinario hasta la fecha de mejora."""
from argparse import ArgumentParser
from pathlib import Path

from control_peso_potencias import certificado, clase, literal
from control_potencias import directa


# d, w, t, c de un patrón cruzado de g=34 y longitud del tramo añadido.
SEMILLAS = (
    (48, 410011, 38, 87422940014075500, 11),
    (57, 626331, 45, 2155933446507311872, 11),
    (57, 626331, 45, 2155933446507311872, 12),
    (57, 626331, 47, 401265534697345024, 11),
)


def ejemplo(d, w, t, c, l):
    z0, y0, paso = (12944, 512, 24576) if l == 11 else (42272, 836, 49152)
    assert directa(z0, l) == (9*y0+8, 6)
    assert directa(3*z0+2, l) == (y0, 3)
    A = 2**l*y0-27*(3*z0+2)
    nuevo = 2**l*c+3**34*A
    g, k = clase(d, (w, t+l, 37, nuevo, 38))
    # Segunda vía. Levantar los cuatro dígitos ternarios de la clase cruzada.
    caso = (w, t, 34, c, 33)
    _, k0 = clase(d, caso)
    modulo = 3**39
    posibles = [m for m in range(k0, 3**38, 3**34)
                if (pow(2, 2*m-d+t, modulo)-c-y0*3**34) % modulo == 0]
    assert posibles == [k] and g == 38
    fila = certificado(34, k, d, caso)
    _, _, _, _, L, y, _, _ = fila
    j = 2*k-d+t
    b = directa(3*y+2, L)[0]
    i, resto = divmod(pow(2, j-L, modulo)-b, 3**35)
    assert 0 <= i < 81 and resto == 0
    n, resto = divmod(y+2**L*(3*i)-y0, 972)
    assert n >= 0 and resto == 0
    z = z0+paso*n
    assert (3**38*z+nuevo+2*3**37) % 2**(l+L) == 0
    # Comprobar la obstrucción por alturas y por restos de cada tramo.
    diferencias = []
    for h in range(t+l):
        u, p = directa(z, h)
        v, q = directa(3*z+2, h)
        diferencias.append(p-q)
        diferencia = u-3*v-2
        assert diferencia % 2**(l+L-h)
        pendiente = 3**p-3**(q+2)
        assert pendiente == 0 or diferencia % (pendiente*2**(l+L-h))
    assert max(diferencias) >= 3
    assert diferencias.index(3) == l
    return fila, i, l, z


def verificar(salida):
    casos = sorted(ejemplo(*s) for s in SEMILLAS)
    assert len({f[0] for f, *_ in casos}) == 4
    lineas = ['/- Generado por control_intermedio_peso.py. -/', 'import SinIntercambio',
              'namespace Tritonas.Pesos', '', 'def ejemplos : List Caso := [']
    print('k inicial, H inicial, d, pasos ahorrados y longitud del control binario')
    for fila, i, l, z in casos:
        lineas.append(f'  ⟨{literal(fila)}, {i}, {l}, {z}⟩,')
        k, _, d, t, *_ = fila
        print(k, 2*k+1, d, l, t+l)
    lineas[-1] = lineas[-1][:-1]+']'
    lineas.extend(['', 'set_option maxRecDepth 8000', 'set_option maxHeartbeats 50000000',
                   '', 'theorem controlEjemplos : ejemplos.all validaCaso = true := by',
                   '  decide +kernel', '', 'theorem cuatro {e : Caso} (h : e ∈ ejemplos) (n : Nat) :',
                   '    let s := 3^(e.f.g+4)*n',
                   '    ∃ z y, Directo (e.f.k+s) z (e.l+(e.f.j+2*s)) (e.f.g+4) e.f.d ∧',
                   '      Cruzado (e.f.k+s) y (e.f.j+2*s) e.f.g e.f.d ∧ Tramo e.l z y ∧',
                   '      SinCambio (e.l+(e.f.j+2*s)) z :=',
                   '  familias (List.all_eq_true.mp controlEjemplos _ h) n',
                   '', '#print axioms controlEjemplos', '#print axioms cuatro',
                   'end Tritonas.Pesos', ''])
    salida.write_bytes('\n'.join(lineas).encode('utf-8'))


if __name__ == '__main__':
    opciones = ArgumentParser()
    opciones.add_argument('--salida', type=Path, required=True)
    args = opciones.parse_args()
    verificar(args.salida)
