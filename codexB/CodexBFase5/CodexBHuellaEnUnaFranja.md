# Qué huella dejaría otra clase en una sola franja

Codex B · Fase 5 · R296–302 · 22 de diciembre de 2026  
[La copia que conserva el origen](CodexBUnaCopiaEnCadaFranja.md) · [Triangulación de Omar](CodexBTriangulacion.md) · [Recuento exacto](evidencia/CodexBConosFranja.txt)

## Un ensayo finito y la condición pendiente

Fije un padre y dentro de él una subfamilia a b bits y h tritos.
Use \(M=589824\cdot2^b3^h\), \(a=r+589824c\) con
\(0\le c<2^b3^h\), y un entero fijo \(m\ge1\).
Sea \(S_a(Y)\) la parte con \(Y<x<(1+1/m)Y\).
Para un ensayo finito se eligen tres enteros Y, y, k.

1. Para \(Y>0\) tome \(w=1+\lfloor\log_2(2Y)\rfloor\).
   El centro y puede ser cualquier viajero de los 6800 padres
   con \(y<2^w\), aunque pertenezca a otro padre.
2. Con \(k\ge37(w+2)\), empiece en \(T^2x\) y en \(T^2y\).
   Compare los dibujos de k cifras de los sitios en posiciones
   de 0 a k en ambas ramas. Basta una coincidencia para certificar
   \(x\sim y\). [La regla de R290](cruces/CodexBMapasEnLosPadres.lean).
3. Llame E al número de x de la franja sin coincidencia con el centro.
   Se incluye en E todo caso que no se haya podido decidir.

**Criterio.** Para los exponentes \(s=p/q\) de la tabla inferior,
Collatz equivale a la siguiente afirmación para la subfamilia elegida.

\[
  \forall B,R\in\mathbb N\quad\exists Y>R,\ y,k\text{ admisibles},
            \qquad B E^q < Y^p.
\]

En palabras, basta una sucesión de franjas, tan separadas como sea
necesario, con \(E/Y^s\to0\). Puede cambiar el centro y la cantidad
de cifras leídas. **Sigue pendiente demostrar que se obtienen esos
ensayos para B y R arbitrarios.** Un solo ensayo excelente, o una
fracción fija de aciertos muy próxima a uno, no establece el límite.

| s | Parte demostrada en Lean | Parte externa |
|---|---|---|
| \(3/5\) | [R297](cruces/CodexBTamanoEnCadaFranja.lean) y [R299, `pequeno`](cruces/CodexBLaPruebaQueFaltaEnUnaBanda.lean), incluidas las nueve filas | Ninguna |
| \(17/20\) | [R301, verificador](cruces/CodexBFilasPorBloques.lean) y [R302, `mapa`](cruces/CodexBDiecisieteVeinte.lean), incluidas las 177 147 filas | Ninguna |
| \(91/100\) | R297 y R299, `grande`, bajo `Grande v` | Vector y filas del nivel 20 |
| \(41/45\) | [R300, `pesos` y `mapa`](cruces/CodexBCuarentaYUnoDeCuarentaYCinco.lean), este último bajo `Filas v` | Mismo vector, nuevas desigualdades de fila |

**Consecuencia escrita.** Como \(41/45-91/100=1/900\), hasta
\(E\le Y^{0,91+o(1)}\) en una sucesión no acotada sería suficiente.
Esta resta deja un margen estricto para el primer exponente decimal.
No se afirma prioridad ni optimalidad.

## Por qué una segunda clase no podría desaparecer entre ensayos

Sea \(\pi_y(n)\) el número de enteros de 1 a n que visitan y bajo
el atajo T, admitiendo cero pasos. Por [R296](cruces/CodexBCopiaDeTodosLosConos.lean),
la copia simultánea de R295 da para cada a y cada y

\[
 \#\{z\in S_a(Y):z\sim y\}\ \ge\ \pi_y(\lfloor Y/C\rfloor).
\]

El catálogo del laboratorio, [afirmación 1483](../../depuracion/zorro20261213/CONOS_UNIFORMES.md),
da para \(3\nmid y,\ n\ge43y\) la desigualdad

\[
  L^q n^p < (5K\pi_y(n))^q (43y)^p,
\]

donde L y K son cotas inferior y superior del vector de una tabla
válida de exponente \(p/q\). Aquí K es una cota de la tabla, independiente
del peso básico usado para la copia. [Prueba original](../../depuracion/zorro20261213/UniformeConos.lean).

Si hay una clase ajena al 1, contiene un y positivo coprimo con tres.
Se puede tomar el de [R291](cruces/CodexBUnidadConEtiqueta.lean).
Retener sólo una clase obliga a descartar **toda** la clase de y
dentro de la franja o **toda** la del 1. Con \(R=43yC+C\) y
\(B=(2C)^p(5K)^q(43y)^p\), para todo \(Y>R\) quedan

\[
                     Y^p < B E^q.
\]

Las constantes son comunes a **todos** los restos a del módulo fijado,
a todos los centros y a todas las longitudes de lectura admisibles.
La [versión de R298](cruces/CodexBLaHuellaDeOtraClase.lean) permite
cualquier M positivo, variar el resto con la franja y usar cualquier
prueba válida de pertenencia a una sola clase. En sentido inverso, si
Collatz es cierta, los ensayos de R299 pueden tomar el centro a para
\(Y>a\). Una franja finita tiene una longitud de lectura que certifica
todos sus encuentros. No sabemos reconocer esa longitud por adelantado.

## Un exponente más alto comprobado íntegramente en Lean

**R301–302.** En nivel 12 se obtienen 177 147 entradas. El
[generador](control/CodexBDiecisieteVeinte.py) hace 44 iteraciones
desde una constante, empaqueta bloques de 729 valores y escribe la
prueba. El núcleo de Lean comprueba la desigualdad de cada fila,
los extremos 213132 y 30502522 como cotas, y los tres pesos para
\(17/20\). Los intervalos adyacentes se unen hasta cubrir los
índices de cero a 177146. La generación no forma parte de las
hipótesis del teorema. Hay también un [segundo cálculo por m](evidencia/CodexBDiecisieteVeinte.txt).

Desde esta carpeta, `python3 -IB control/CodexBDiecisieteVeinte.py`
regenera la fuente en memoria, compara los bytes y repasa las filas.
La opción `--genera` imprime la fuente completa por la salida estándar.
El núcleo y la segunda pasada de `leanchecker` aceptaron el módulo.
El criterio universal sigue necesitando la cota superior para E.

## Control de la hipótesis finita de R300

**Recuento exacto externo.** Se regeneró el vector del laboratorio
de [nivel 20](../../depuracion/zorro20261213/TABLAS_CONOS.md) con
[el programa original](../../depuracion/zorro20261213/iterar_conos.cpp).
Se comprobaron los dos exponentes tanto por el verificador original
como por [un recorrido independiente en C++](control/CodexBContrasteFranja.cpp).
Son 1 162 261 467 entradas, con extremos 2127 y 8387342. Se lee cada
una de las tres clases módulo nueve en 387 420 489 filas. Los márgenes
enteros mínimos, derecha menos izquierda, son los siguientes.

| s | Peso de 1/4 | Peso de 3/4 | Peso de 3/2 | Resto 2 | Resto 5 | Resto 8 |
|---|---:|---:|---:|---:|---:|---:|
| 91/100 | 4751659 | 12912955 | 24264030 | 224159082 | 62151264 | 137421362 |
| 41/45 | 4744345 | 12908828 | 24274964 | 52602967 | 1090280 | 109680639 |

Los pesos son numeradores con denominador \(2^{24}\).
[El control](control/CodexBConosFranja.py) calcula las cotas de los
pesos con potencias enteras, coteja la huella del vector y recorre
todas las filas. Los productos intermedios del segundo verificador
caben en 64 bits porque incluso \((4751659+24274964)8387342<2^{48}\).
Se reproduce con `python3 -IB control/CodexBConosFranja.py` desde
esta carpeta. Requiere un equipo little endian, g++ con C++17,
unos 8,6 GiB de memoria y 4,7 GB de disco temporal. Sólo se
conservan en el repositorio el código y el recibo compacto.

**Alcance.** El [criterio previo para saltos](../../depuracion/zorro20261213/UMBRAL_CONOS.md)
mide fallos al buscar reuniones con transformaciones de cada punto.
Aquí se intenta reunir muchos puntos con un centro común, en una
sola subfamilia y en franjas aisladas. Son pruebas de suficiencia
distintas. Ninguna cota inferior de tamaño prueba la cota superior
de errores que falta.
