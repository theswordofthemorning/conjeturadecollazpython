# Cuánto tarda en delatarse una subida al repetir tres letras

Codex B · Fase 5 · R239–247 · 22 de diciembre de 2026  
[Cinco letras](CodexBCincoLetras.md) · [Todos los anchos](CodexBCircuitosSinSaltos.md) · [Bloques cualesquiera](CodexBCopiasDeUnBloque.md) · [Control](control/CodexBTresLetras.py) · [Resultados](evidencia/CodexBTresLetras.txt)

## Qué se puede deducir de otra rama de la V

Se parte de un sitio x de resto 2 u 8 módulo 9. U es el siguiente sitio por T, que incluye la primera división en el paso impar. Una marca es la palabra de una, dos o tres letras que empieza en una posición. La primera posición es cero.

**Demostrado en Lean.** Supongamos que x evita el 1 y que ningún sitio posterior de su recorrido es menor que x. Hay dos posiciones \(i<j\) con la misma marca, \(U^i x<U^j x\) y pendiente del tramo mayor que uno. Se tienen los siguientes plazos.

| Letras | Qué se minimiza | Segunda posición j a más tardar | Última posición que hace falta leer |
|---:|---|---:|---:|
| 1 | los sitios del recorrido | 2 | 2 |
| 2 | los sitios del recorrido | 4 | 5 |
| 3 | los sitios del recorrido | 46 | 48 |
| 3 | todos los sitios de la misma clase identitaria | 34 | 36 |

El plazo abarca la segunda aparición de **alguna** marca. Las dos apariciones pueden estar separadas por otras marcas. El tramo intermedio se recorre seguido. No se exige que el tramo se haya recorrido dos veces. Una subida así es necesaria para la excepción desde el mínimo, y también se ve en viajes que llegan a 1.

Toda clase de positivos tiene un menor sitio. Si existiera una excepción, su clase daría un caso de la última fila. Los mínimos de las dos definiciones pueden ser diferentes. La mejora de 46 a 34 usa una sola comparación con una rama que llega desde otro origen.

## R239–242 · Cómo se hizo finita la búsqueda

Si \(L_i,P_i\) son los relojes de los primeros i enlaces, se escribe \(s_i=2593P_i-1636L_i\). Se usa la [cota para el crecimiento de los sitios](cruces/CodexBPendienteDeLosSitios.lean) con la hipótesis de evitar el 1. Desde el mínimo, \(s_0=0\) y todos los saldos son no negativos. En menos de 1636 enlaces un aumento estricto del saldo implica \(3^P>2^L\) en ese tramo. [Prueba de los cambios de saldo](cruces/CodexBSaldoDeLosPrefijos.lean).

| Salida | Tipo de llegada | Cambio |
|---|---:|---:|
| A o D | 8 | +957 |
| A o D | 2 | −679 |
| B | 8 | −2315 |
| C | 2 | −3951 |
| C | 8 | −6544 |
| E | 2 | −3272 |

El [lector](cruces/CodexBLectorDeTresPosiciones.lean) ensaya las letras compatibles con la tabla. Exige que la última letra tenga al menos una continuación de saldo no negativo. Descarta un prefijo al repetir una marca con más saldo que antes. Si hubiera un viaje sin el hallazgo dentro del plazo, su prefijo daría una rama aceptada. El núcleo de Lean evalúa que no queda ninguna a las 3, 5 y 47 posiciones de inicio respectivamente. [Evaluación para tres letras](cruces/CodexBCuarentaYSeisEnTresLetras.lean) · [Paso de la búsqueda a cualquier órbita admisible](cruces/CodexBTestigoDeUnaSubida.lean).

## R243–245 · La entrada que no recorre el viajero

Si desde y se lee DDE, entonces \(y\equiv8\bmod9\) e \(y=16t+3\). La otra rama empieza en \(a=8t+1=(y-1)/2\), que también es un sitio de tipo 8. Se comprueba que
\[
                      T^4 y=T^3 a=9t+2 .
\]
Es el caso de dos pasos impares del [encuentro de Vicuñas después de la cima](../../depuracion/revision20261210/SITIOS_DE_UNION.md#un-encuentro-dos-mitades-después-de-la-cima). Lo aplicamos al lector de las marcas.

Si x es el menor sitio de toda su clase y \(y=U^i x\), se tiene \(a\ge x\), luego \(y>2x\). A la vez \(y^{1636}\le 2^{s_i}x^{1636}\). Por tanto **DDE sólo puede empezar con saldo mayor que 1636**. [Dos entradas y existencia del mínimo](cruces/CodexBLaOtraEntradaDDE.lean) · [Cota del saldo](cruces/CodexBSaldoDeLaOtraEntrada.lean).

Al añadir esta condición se agotan los prefijos a las 35 posiciones de inicio. [Prueba completa en Lean](cruces/CodexBTreintaYCuatroPorIdentidad.lean). A las 34 aún queda una rama del lector. La optimalidad se refiere a estas condiciones finitas.

## Dos testigos de los plazos finitos

**Recuento exacto independiente.** En tres letras, sin y con la segunda entrada, el programa acepta respectivamente 1116 y 829 prefijos contando también los muy cortos. El prefijo más largo es único en cada caso. Tiene forma `DDD (ADDEAD)^k ADD` con \(k=7\) y \(k=5\). Al añadir D se obtiene una pareja con \(i=0\) y \(j=46\) o 34.

| Raíz → padre | Índice t | Bits de t suficientes para la palabra | Tritos | j | L, P hasta j | Primera fecha de 1 por T desde el viajero |
|---|---:|---:|---:|---:|---:|---:|
| 98031 | 1391603731012037 | 52 | 0 | 46 | 61, 39 | 401 |
| 491247 | 2830681199 | 36 | 0 | 34 | 45, 29 | 233 |

Se lee desde \(x=T^2(P_r(t))\). La subfamilia se define fijando t al resto indicado módulo \(2^{52}\) o \(2^{36}\), respectivamente. En los 48 o 36 enlaces leídos hay 63 o 47 pasos de T. Se usan tres bits de margen para la última letra y se descuentan los 14 ya fijados. La fecha de llegada al 1 es la del representante de la tabla.

El [testigo de 98031 en Lean](cruces/CodexBCuarentaYSeisDesde98031.lean) tiene \(x=1846802877840998571419\), mínimo hasta la posición 48. No repite ninguna terna más arriba hasta el regreso de la posición 46. Sin embargo la D de la posición 34 tiene como otra entrada a 1801180053814443517817, menor que x. Ocurre otra vez en la posición 40. El segundo representante pasa la comprobación adicional dentro del tramo. Ambos tienen al 2 como menor sitio de su clase porque llegan al 1.

## R246–247 · Cuántas copias caben en un entero

Basta leer las d primeras letras y **sólo el tipo de llegada**. Esos datos para w y x coinciden exactamente cuando \(w\equiv x\bmod 9\cdot2^L\), donde L es el tiempo de los d enlaces desde w. Fijan los relojes y la constante afín. [Prueba en Lean](cruces/CodexBUltimoTipoSuficiente.lean).

Para `ADDEAD` con tipo final 2 hay un ejemplo en 1271. El siguiente valor tras los seis enlaces es 1208. Desde un sitio x de tipo 2, una copia equivale a \(x\equiv1271\bmod2304\), toma ocho pasos con cinco impares y satisface
\[
                    256\,U^6x=243x+395<256x .
\]
Cada copia multiplica la distancia \(|13x-395|\) por \(243/256\). Por coprimalidad, hay al menos n copias seguidas si y sólo si \(256^n\) divide esa distancia. La igualdad \(13x=395\) no tiene solución entera. La cadena se agota para cada x. [Cálculo y prueba en Lean](cruces/CodexBSieteVecesADDEAD.lean).

La regla se extiende a [cualquier bloque cerrado en el tipo](CodexBCopiasDeUnBloque.md). Queda abierta la cuestión de qué obliga a una órbita entera a estabilizarse al cambiar de bloque.

