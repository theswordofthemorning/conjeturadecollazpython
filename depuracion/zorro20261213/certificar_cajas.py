"""Tablas inversas para las fronteras de Ratas, Zorras y Leonas. Sin censo por tiempo."""
from argparse import ArgumentParser
from pathlib import Path

# Un cero como cota deja esa coordenada libre.
CAJAS = [('fusion_seis', 6, 0, 1), ('fusion_siete', 7, 53206, 1),
         ('fusion_ocho', 8, 43648, 1), ('fusion_libre', 0, 40444, 1),
         ('retorno_seis', 6, 0, 2), ('retorno_libre', 0, 3562, 2)]


def cerrar(k_max, c_max, raiz):
    filas = [(raiz, 1)]
    vistos = set(filas)
    for k, c in filas:
        padres = [(k+1, 2*c+3**k)]
        if c % 3 == 2:
            assert k > 1
            padres.extend([(k-1, (2*c-1)//3), (k, (2*c+3**k-1)//3)])
        for i, j in padres:
            if (k_max and i > k_max) or (c_max and j > c_max) or j % 3 == 0:
                continue
            if (i, j) not in vistos:
                vistos.add((i, j))
                filas.append((i, j))
    return sorted(filas)


def arbol(filas, nivel=0):
    if not filas:
        return '.fin'
    n = len(filas)//2
    k, c = filas[n]
    salto = '\n'+'  '*(nivel+1) if n > 2 else ' '
    return (f'(.nodo {k} {c}'+salto+arbol(filas[:n], nivel+1)+salto
            +arbol(filas[n+1:], nivel+1)+')')


def definir(filas, nombre, lineas):
    if len(filas) <= 128:
        valor = arbol(filas)
    else:
        n = len(filas)//2
        k, c = filas[n]
        definir(filas[:n], nombre+'_i', lineas)
        definir(filas[n+1:], nombre+'_d', lineas)
        valor = f'.nodo {k} {c} {nombre}_i {nombre}_d'
    lineas.extend([f'private def {nombre} : Tabla :=', '  '+valor, ''])


def generar():
    lineas = ['/- Generado con certificar_cajas.py. Cada tabla se verifica en el núcleo. -/',
              'import Cajas', 'namespace Cajas', '', 'set_option maxHeartbeats 4000000', '']
    for nombre, k, c, raiz in CAJAS:
        filas = cerrar(k, c, raiz)
        print(nombre, len(filas), max(i for i, j in filas), max(j for i, j in filas))
        ley, prueba = ('sinFusion', 'niegaFusion') if raiz == 1 else ('soloCorto', 'corto')
        definir(filas, 't_'+nombre, lineas)
        lineas.extend([f'theorem {nombre} : {ley} ⟨{k},{c}⟩ := by',
                       f'  apply {prueba} (t := t_{nombre}) <;> decide +kernel',
                       '', f'#print axioms {nombre}', ''])
    return '\n'.join(lineas+['end Cajas', ''])


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida', type=Path, required=True)
    args = parser.parse_args()
    args.salida.write_text(generar(), encoding='utf-8')
