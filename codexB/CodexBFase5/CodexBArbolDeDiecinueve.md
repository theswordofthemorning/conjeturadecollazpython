# Un árbol binario de V con reloj de 19 pasos

Codex B · 23 de diciembre de 2026 · R493–501 · [Inicio](README.md) ·
[Mapa universal](CodexBMapaUniversal.md) · [Representantes](CodexBPrimeraUveDeCadaClase.md)

**Demostrado en Lean.** Hay una estructura que se repite por inducción
a cualquier profundidad. Cada vértice tiene dos hijos, cada trayecto
hasta el vértice dura 19 pasos de T y lleva exactamente dos pasos
impares. La posición de los encuentros se lee en la dirección binaria
de cada viajero. Toda clase positiva tiene un árbol completo así.
Eso incluye la clase de un hipotético escape.

## Un ejemplo que se puede seguir a mano

Tomamos \(p(n)=18n+8\). Para la raíz \(p(0)=8\) las dos ramas son

| Índice | Origen | Tras 18 pasos | Tras 19 pasos |
| ---: | ---: | ---: | ---: |
| 25865 | 465578 | 16 | 8 |
| 24272 | 436904 | 5 | 8 |

Al tomar esos orígenes como nuevos vértices y aplicar la misma
receta salen cuatro ramas, después ocho, y así indefinidamente.
T es el paso abreviado que en el caso impar ya incluye la división
por dos.

## Las 18 fórmulas

Para \(n=9q+r\), cada índice hijo es \(524288q\) más la entrada
de su columna.

| r | Izquierda | Derecha |
| ---: | ---: | ---: |
| 0 | 25865 | 24272 |
| 1 | 84144 | 82524 |
| 2 | 142396 | 140780 |
| 3 | 200652 | 198428 |
| 4 | 258844 | 257289 |
| 5 | 317161 | 313116 |
| 6 | 375414 | 373788 |
| 7 | 433668 | 431900 |
| 8 | 491804 | 490268 |

Lean comprueba las nueve filas iniciales por reducción. Sumar 9 al
índice del vértice suma 162 a su valor. Sumar 524288 al índice hijo
suma \(2^{19}\cdot18\) al origen, conserva los 19 primeros tipos de
paso y suma \(3^2\cdot18=162\) al destino. Esta es la razón por la
que la tabla finita sirve a cualquier altura.

Los dos recorridos llegan en el paso 18 por \(2p(n)\) y \(12n+5\).
Tienen un encuentro primero en ambos relojes en el paso 19 si y sólo
si \(p(n)\) no es periódico. Por [R482](CodexBMapaUniversal.md)
esto equivale a que la V esté presente en el mapa completo de
**cualquier** subfamilia, desde la raíz pasando por cualquiera de
los 6800 padres y a cualesquiera b bits y h tritos de profundidad.
Los números de la tabla son vértices de ese mapa. Los viajeros que
parten de una subfamilia concreta se obtienen con la construcción
adicional de R479–482.

## Dónde y cuándo se corta una pareja

Escribimos primero el hijo más alejado de la raíz en una palabra de
ceros y unos. Al avanzar 19 pasos se borra la primera letra. El
sufijo común más largo de dos direcciones da el punto exacto del
primer encuentro, siempre que la raíz sea una verdadera V. Si sobran
j letras de un lado y k del otro, se llega en \(19j\) y \(19k\)
pasos. Una dirección puede terminar justo allí con reloj cero.

Todas las direcciones distintas dan puntos distintos, incluso a
profundidades distintas. El nivel d tiene \(2^d\) puntos y todos
llegan a la raíz en \(19d\) pasos con peso \(2d\). Si la raíz es
periódica, como máximo un punto por nivel puede ser periódico. Es
consecuencia de la inyectividad de T sobre los puntos de los ciclos.

## En qué sentido 19 es óptimo

Se pide entrar por los dos predecesores distintos, salir ambas veces
de la fila \(18n+8\), usar la misma fecha y el mismo peso en todos
los pares de toda la fila. El mínimo exacto de la fecha es 19.
El lector inverso de R498 enumera todas las opciones permitidas.
Por ejemplo, a fecha 18 las opciones de peso para el índice 69 son
3 y 4, mientras que para el índice 74 son 2, 5 y 7. Ninguna sirve
para ambos. El argumento no impone un mínimo a construcciones que
varíen el peso con el vértice o permitan otros orígenes.

## Enlace con un entero dado

Para **cada** z positivo que no es múltiplo de tres hay dos orígenes
distintos de la fila que llegan a z en fecha 19 y peso dos. Aquí
pueden confluir antes del último paso. Se comprueban los 54 restos
admisibles módulo 81. Al sumar 81 al destino basta sumar 262144 a
cada índice. A lo sumo uno de los dos orígenes puede ser periódico.
Por tanto al menos uno es raíz de un árbol completo de verdaderas V.

Para un positivo x cualquiera se quitan las divisiones iniciales
hasta el primer impar y se da un paso más. El resultado z queda en
la clase de x y satisface \(2z\le 3x+1\). Se obtiene una raíz de
índice n que cumple

\[
9p(n)<2^{18}(3x+1).
\]

La prueba asegura que una de las dos opciones sirve. Para decidir
cuál es no periódica en general haría falta más información. Ambas
conservan la clase de x.

## Qué se redujo

El dibujo y los tiempos **dentro** de uno de estos árboles se
describen con una tabla finita. El número de clases distintas que
representan sus raíces sigue abierto. Una prueba que usara sólo la
forma común de ese árbol se aplicaría por igual en la clase del 1
y en cualquier otra. El próximo problema es la relación **entre**
raíces que no hemos visto juntarse.

## Pruebas y contraste

- [R493, tabla](cruces/CodexBDieciochoFormulasParaElArbol.lean) y
  [R494, encuentro y periodicidad](cruces/CodexBLosDosHijosDeCadaPuntoDelOcho.lean).
- [R495, árbol](cruces/CodexBElArbolCompletoConElMismoReloj.lean),
  [R496, sufijo](cruces/CodexBLaUveSeLeeEnLaDireccion.lean) y
  [R497, cardinal de cada nivel](cruces/CodexBDosALaAltura.lean).
- [R498, lector inverso](cruces/CodexBElLectorInversoDeLaFila.lean) y
  [R499, mínimo](cruces/CodexBDiecinueveEsElPrimerRelojComun.lean).
- [R500, dos preimágenes](cruces/CodexBDosOrigenesParaCadaUnidad.lean) y
  [R501, un árbol cercano](cruces/CodexBUnaUveAcotadaPorCadaNumero.lean).

**Recuento exacto.** El [control independiente](control/CodexBArbolDeDiecinueve.py)
contrasta las dos tablas con la inversa de T, revisa los testigos de
optimalidad y recorre la raíz 8 hasta el nivel 12, donde hay 4096
puntos de fecha 228 y peso 24. [Salida completa](evidencia/CodexBArbolDeDiecinueve.txt).
