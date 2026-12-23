# Qué cambia al olvidar el segundo origen de 8

[Inicio](README.md) · [Reglas](CodexBCancelarV.md) · [Igualdad de límites](CodexBIgualdadV.md)

## Tres recorridos a mano

| Inicio | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 9 | 14 | 7 | 11 | 17 | **26** | 13 | 20 | 10 |
| 69 | 104 | 52 | **26** | 13 | 20 | 10 | 5 | **8** |
| 75 | 113 | 170 | 85 | 128 | 64 | 32 | 16 | **8** |

Conservar el menor de cada destino deja a 9 y 69. Al pedir después
sitios disjuntos se pierde al menos uno de los dos por el 26.
En cambio los tramos de 9 y 75 son disjuntos. Como 9 es el que más
pesa, el óptimo del trío sube exactamente \(3/226\) al readmitir a 75.

**Recuento exacto sobre todo el corte.** En la
[tabla de las hojas activas menores de 76](evidencia/CodexBTresHojas.csv),
los mejores disjuntos entre los primeros de cada destino son
\(9,27,39,57,63\). Si se mantienen todos los candidatos se puede
añadir a 75 y se obtiene el óptimo. La misma diferencia del trío
se conserva. Es la diferencia entre dos maneras de elegir caminos
disjuntos. La diferencia \(\Delta_n\) de [la ficha anterior](CodexBIgualdadV.md)
compara otros dos máximos.

## Cómo se certifica que son óptimos

Para cada sitio v del grafo se indica un pago \(p_v\ge0\). Si para
cada tramo candidato la suma de sus pagos cubre su peso, una lista
de tramos disjuntos no puede pesar más que la suma de todos los
pagos. Basta exhibir una lista con igualdad. **Demostrado en Lean**
en [DualV](lean/CodexBDualV.lean). En la tabla cada par `sitio=pago`
figura en los recorridos donde se le ve. Para sumar los pagos
globales se cuenta cada sitio una vez. Hay dos columnas de pagos,
para la selección completa y para la restringida a los primeros.

**Prueba escrita del algoritmo en el caso sin ciclos.** Se ordenan
los sitios con cada arista orientada hacia un sitio posterior.
Al procesar v, para cada camino que acaba en v se calcula la parte
de su peso aún sin cubrir. Se asigna a v la mayor de estas partes
y cero, y si es positiva se recuerda un camino que la exige.
Todos los caminos quedan cubiertos. Los recordados tienen igualdad
pues, al terminar en v, no reciben más pagos.

Se recorren los recordados en orden inverso, admitiendo cada camino
que no choque con los ya elegidos. Si un camino que termina en v
choca con uno elegido, el elegido pasa por v. En efecto desde el
choque ambos siguen las mismas aristas y el elegido termina después.
Así se recoge todo pago positivo una sola vez. La lista obtenida
certifica el máximo.

[El programa](control/CodexBIgualdadV.py) comprueba la cobertura y
la igualdad con fracciones exactas. Descarta los tramos con repetición
interna para la prueba fuerte. Si queda un ciclo en la unión, detiene
este algoritmo sin declarar un máximo. Además contrasta por enumeración
directa ambos máximos para los cortes 32 y 64 y cada plazo de 0 a 15.
La definición matemática de los dos máximos admite cualquier grafo.

## El mismo problema en plazos arbitrarios

**Demostrado en Lean.** Se cambia a la vez cada origen a por
\(a'=64a+21\). Su primer paso va a \(64T(a)\) y tras seis
divisiones está en \(T(a)\). Después de j sustituciones, los
destinos de la tabla se conservan al plazo \(6j+8\). Los recorridos
prolongados desde las copias de 9 y 75 siguen siendo simples y
disjuntos. La copia de 69 llega antes al 26 que la de 9 y empata
al final con la de 75.

Para controlar los sitios añadidos basta que todos los destinos
originales estén por debajo de cada primer paso del grupo de caminos
disjuntos. Una colisión se puede prolongar hasta que una fecha sea
la final. La otra no puede estar entre los pasos nuevos
\(2^rT(a)\) por la cota de altura, ni en el origen porque es hoja.
El resto se reduce al caso inicial.

Para \(n=6k+4\), al elegir \(j=5k+2\) se obtiene \(6j+8=5n\)
y los tres comienzos caben bajo \(32^n\). Esto verifica la
incompatibilidad **dentro del trío** en infinitos niveles. La
pérdida de peso correspondiente es \(64^{-j}3/226\), que tiende a
cero. El argumento deja abierta la comparación con todas las otras
hojas de esos cortes.

Fuentes [RetrasoV](lean/CodexBRetrasoV.lean) y
[TresHojas](lean/CodexBTresHojas.lean).
