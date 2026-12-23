# La regla ejecutable de las dos cimas

[Inicio](README.md) · [Qué es L*](CodexBLimite.md) · [Árbol podado](CodexBPoda.md) · [Plazo del récord](CodexBSexta.md) · [El 27](CodexBVeintisiete.md)

## La pregunta local

En cada impar admisible x, la primera cima par es \(P=p(x)\).
Al abrir P en el cálculo físico de L se retira un nombre. Al repetir
el cálculo en copias suficientemente precisas de x, el nombre
retirado tiene la forma \(y+bt\). El intercepto \(y=L_*(x)\)
está bien definido aunque se excluya el centro de la progresión.

**Demostrado en Lean.** Se puede obtener y directamente con uno
o dos árboles inversos finitos de valores ordinarios. La función
[`CodexBAlgoritmoPrecio.siguiente`](lean/CodexBAlgoritmoPrecio.lean)
es ejecutable y el teorema `correcto` la identifica con `limite`
en **todo natural**. Fuera de los admisibles ambas funciones se
extienden por la identidad. La prueba anterior del intercepto
aseguraba que existía. Esta regla dice cómo encontrarlo sin levantar x.

## Algoritmo

En un árbol de cima R, cada entrada z llega a R por primera vez en
i pasos, sin tocar ni superar R antes de la fecha i. Asigne la clave
\[
             (\rho_R(z),z)=(2^i/3^{w_i(z)},z)
\]
con orden lexicográfico. Para una raíz R la clave es \((1,R)\).
Conservar solo las entradas cuyas claves y las de **todos los sitios
anteriores a R en su recorrido**, desde cada sitio hasta R, sean
menores que el corte indicado. La raíz queda fuera de la selección.

1. **Izquierda.** Use R=P y corte \((1,P)\). Elija la mínima
   \((\alpha,a)\) de las entradas conservadas.
2. **Salida.** Desde P siga el atajo y el factor
   \(f_k=3^{w_k(P)}/2^k\). Empieza en 1. Deténgase si \(f_k<\alpha\)
   o \(f_k>1\). Se puede interrumpir también al completar el
   [plazo finito](CodexBSexta.md) sin récord. En el caso bajo y en
   este último caso devuelva a. La igualdad con el umbral inferior
   por sí sola no autoriza detenerse.
3. **Derecha.** En el caso alto sea \(Q=T^kP\). Use R=Q y corte
   \((1/f_k,P)\). Elija la mínima \((\beta,b)\) de las entradas
   conservadas. Compare ahora
   \[
            (\alpha/f_k,a)\quad\text{y}\quad(\beta,b).
   \]
   Devuelva el entero del par **mayor**, el que se retira al
   fusionarse las dos salidas.

Es importante llevar ambas claves al mismo sitio Q antes de
compararlas. La segunda coordenada desempata. No se cambia el
orden de las paridades ni se redondean logaritmos.

## El primer y último paso de la vuelta del 27

Para x=27 se tiene P=62. El menor de la izquierda es
\((4/9,27)\). Desde 62 se pasa por 31, 47 y 71. En la tercera
fecha \(f=9/8\). A la derecha gana \((4/9,31)\) bajo el corte
\((8/9,62)\) en 71. Las dos claves comparables son
\((32/81,27)\) y \((4/9,31)\). Se retira 31, por lo que
\(L_*(27)=31\).

Desde 607 la cima es 4616. De 1129 entradas distintas de la raíz
sobrevive como mínimo 27 con \(\alpha=2^{45}/3^{33}\). A fecha
14 desde la cima se llega a 23 con \(f=81/16384<\alpha\).
Se devuelve 27 sin buscar otro árbol.

## Por qué funciona

Una copia suficientemente precisa transforma la comparación de
claves en comparación ordinaria de enteros. Además cada arista
conserva su fecha y actúa sobre dos coeficientes enteros. Por tanto
las entradas que respetan un corte se corresponden exactamente con
los orígenes que salen por R bajo el techo copiado. Su primera
entrada por precio da el líder de esa salida en todas las copias.
[Corte](lean/CodexBUmbralArbol.lean) y
[correspondencia de líderes](lean/CodexBRamasPrecio.lean).

Antes del primer récord la pendiente en cada fecha positiva es
estrictamente menor que 1. Las copias de esos sitios quedan bajo la
cima copiada. Una caída por debajo de \(\alpha\) proporciona un origen
menor que el líder de la izquierda después de abrir la cima. Si jamás
hay récord, T se repite y la pendiente puede hacerse tan pequeña como
se quiera. [Caída](lean/CodexBCimaBaja.lean) y
[parada anticipada](lean/CodexBParadaPrecio.lean).

En caso de récord, Q supera físicamente a P. El recorrido que parte de
la cima copiada sale por la copia de Q. La otra rama existe porque P
es par y su mitad estaba bajo el techo anterior. Su líder es el mínimo
que lee el corte interior en Q. Se retira el mayor de ambos líderes.
[Construcción del corte](lean/CodexBCimaSube.lean) y
[fusión](lean/CodexBRetiradoPrecio.lean). Basta que la progresión
en la cima tenga algún paso positivo, pues puede cruzarse con la
progresión afín de las cimas de x. La unicidad del intercepto da y.
[Lema de lectura](lean/CodexBLecturaCima.lean).

La implementación en Lean enumera por inversas con profundidad
acotada por R−1, filtra entradas y reduce la lista en una pasada.
Usa \(r=P\) para el plazo y se detiene antes si cruza cualquiera
de los dos umbrales. [Enumeración](lean/CodexBListaRamas.lean) y
[mínimo](lean/CodexBMinimoPrecio.lean). La finitud matemática no
garantiza que todos los árboles sean pequeños.

## Controles reproducibles

En el directorio de los módulos compilados con el entorno de
[verificación](CodexBPruebas.md), las siguientes líneas de Lean
ejecutan la vuelta.

```lean
import CodexBAlgoritmoPrecio
open CodexBAlgoritmoPrecio
#eval [27,31,91,103,175,111,283,319,159,607].map siguiente
-- [31,91,103,175,111,283,319,159,607,27]
```

La implementación independiente en [Python](control/CodexBPrecio.py)
corta cada rama en cuanto fracasa una comparación. En la carpeta de
fase 5 de B se puede ejecutar

```sh
python3 -I -B control/CodexBPrecio.py --comparar 600000
```

[Tabla de decisiones](evidencia/CodexBPrecio.csv). Las columnas
`n_izq` y `n_der` excluyen la raíz. El caso bajo no necesita las
cuatro columnas de la derecha. **Recuento exacto** de coincidencias
con la regla física L mediante otro algoritmo, el de
[componentes por altura](control/CodexBTechos.py). Coinciden en las
100 000 cimas \(P\equiv2\pmod6,\ 1\le P\le600000\).
La igualdad universal \(L=L_*\) sigue abierta.

