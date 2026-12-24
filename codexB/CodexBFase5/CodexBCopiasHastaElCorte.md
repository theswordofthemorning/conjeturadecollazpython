# Copias exactas hasta el corte elegido

Codex B · 23 de diciembre de 2026 · R526–530 · [Inicio](README.md) ·
[Una subfamilia](CodexBPerfilesDeUnaSubfamilia.md) · [Idea de Omar](CodexBDeLoInfinitoALoFinito.md)

**Demostrado en Lean.** Hay una diferencia entre elegir primero los
prefijos o elegir primero el corte. Es decisiva para convertir el
problema infinito en una comprobación finita.

| Qué queda fijo | Qué se puede demostrar |
| --- | --- |
| Se fija el corte K y después se eligen las raíces | Existen tantas raíces consecutivas como se pida con todos sus descendientes hasta K en la misma clase elegida. |
| Se fijan dos raíces positivas distintas y después se aumenta K | Que las respuestas de ambas coincidan siempre para cada continuación común equivale a Collatz. |
| Se fija un conjunto finito de raíces distintas y falla Collatz | A partir de cierta profundidad todas sus filas de respuestas son distintas dos a dos, en cada profundidad. |

Las raíces aquí son los índices a los que se añaden cifras binarias.
El [árbol de 19 pasos](CodexBArbolDeDiecinueve.md) se formaba por
antecesores de Collatz. Estos dos tipos de árbol tienen funciones
diferentes.

## El precio de guardar el prefijo

Para \(F(n)=a+mn,\ m>0\), cada fila contiene las respuestas de
\(F(2^dp+i)\), con p fijo y \(0<i<2^d\), a la pregunta de pertenencia
a una clase positiva concreta. Se empieza por \(0\le p<N\).
Una regla puede guardar cierta información de p y usar después i para
responder. Incluso se permite cambiar la regla con d.

Si Collatz falla, desde algún valor de d esa información necesita al
menos N estados distintos, pues ninguna pareja de filas coincide.
Bastaría **ahorrar un estado** para un N fijo mayor que uno en
profundidades sin cota para demostrar Collatz. El enunciado se limita
a resumir el prefijo antes de conocer la continuación. Se refiere a
responder siempre de forma exacta.

## Por qué se puede imitar cualquier corte finito

Se hace que una misma colección de tramos consecutivos llegue a un
vértice con el mismo peso en una fecha d. Para incluir una
continuación t de longitud \(k\le K\), se escribe

\[
2^{K-k} F(2^k p+t)=m2^K p+2^{K-k}(a+mt).
\]

El segundo sumando queda entre cero y \((a+m)2^K\). Basta pedir
un ancho finito que cubra todos los sumandos y todas las raíces p
deseadas. Después se quitan las \(K-k\) divisiones iniciales. Cada
nivel k llega en fecha \(d-K+k\) y todos usan el mismo número de
pasos impares. Las raíces se pueden colocar incluso bajo un prefijo
binario elegido y a todas las profundidades suficientemente grandes.

## Dos casos reproducibles

**Recuento exacto.** En los enteros, las raíces 420 y 421 y sus
continuaciones de cero, uno y dos bits dan 14 puntos que pasan por
38 con peso 6. En la fila \(F(n)=18n+8\), las raíces 408057 y
408058 dan el siguiente ejemplo. Se incluyen las continuaciones de
puros ceros.

| Bits agregados | Puntos | Menor | Mayor | Pasos hasta 20 | Impares |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 2 | 7345034 | 7345052 | 128 | 69 |
| 1 | 4 | 14690060 | 14690114 | 129 | 69 |
| 2 | 8 | 29380112 | 29380238 | 130 | 69 |
| 3 | 16 | 58760216 | 58760486 | 131 | 69 |

Llegar juntos a 20 da una identidad verificable para esos 30 puntos.
Pueden haberse unido antes. La tabla por sí sola nada dice sobre las
continuaciones de cuatro bits o más.

[Control en Python](control/CodexBPerfilesBinarios.py) ·
[Salida exacta](evidencia/CodexBPerfilesBinarios.txt).

## Archivos de prueba

- [R526, filas distintas](cruces/CodexBTodasLasFilasSonDistintas.lean).
- [R527, memoria de un observador](cruces/CodexBTodaLaMemoriaDelPrefijo.lean).
- [R528, tramos simultáneos](cruces/CodexBUnRectanguloEnteroAUnaMismaFecha.lean).
- [R529, copias de altura finita](cruces/CodexBLaCopiaCompletaHastaCualquierAltura.lean).
- [R530, orden de los límites](cruces/CodexBLasDosDireccionesDelLimite.lean).
