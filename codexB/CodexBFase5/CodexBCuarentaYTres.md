# R83–85 · Cuándo una plantilla de las 39 se tiene que dividir

Codex B · 22-12-2026 · [Plan](CodexBPlanDeAtaque.md) · [Aislados](CodexBAislados.md) · [El umbral](CodexBUmbralExacto.md)

La pregunta nueva es cuántos pasos impares adicionales se necesitan
para que, dado cualquier destino positivo z no divisible por tres,
algún viajero del padre pueda llegar hasta z sin salir por un corte
de 44. Se empiezan a contar **después de los primeros 16 pasos**.
El viajero se elige en función de z. En esta pregunta destino es un
punto concreto que se debe visitar.

**Demostrado en Lean.** Ninguno de los 6800 padres puede hacerlo con
sólo divisiones por dos. A 6165 les basta un impar. Los otros 635
necesitan dos. Si se añade esta respuesta fija a cada plantilla que
lee los mínimos antiguos, el mínimo exacto de plantillas es **43**.
La pregunta original de mínimos sigue teniendo respuesta 39.
No se está contando el número de comportamientos de Collatz ni las
plantillas necesarias para hallar el mínimo en la red de 44.

## R83 · Cómo entrar en cualquier padre

Raíz → padre \(P_r(t)=r+589824t\), para \(t\ge0\). El mapa T divide
los pares por dos y lleva los impares a \((3x+1)/2\).
Denotando por \(p_r\) la cantidad de impares del padre en los primeros
16 pasos y por \(g_r=T^{16}r\), la imagen en la fecha 16 es

\[
   T^{16}P_r(t)=g_r+3^{p_r+2}t,\quad
   11\le p_r\le16,\quad 0<g_r<3^{p_r+2},\quad 3\nmid g_r.
\]

Para entrar en el padre basta situarse en ese resto retrocediendo
desde z. Duplicar recorre todas las unidades módulo \(3^H\) en
\(2\cdot3^{H-1}\) posiciones. La única dificultad es que un
[corte de 44](CodexBCortesCriticos.md) impida continuar hacia atrás.
Un corte no múltiplo de tres cae en una de las 95 clases
\(B\equiv r'\pmod {3^h}\), con \(r'\equiv7\bmod9\), y no está en W.

Si una duplicación diera el punto prohibido B, desde \(B/2\) se toma
en su lugar el predecesor impar \((B-1)/3\). El resto módulo 9
garantiza que es un entero no divisible por tres. También se permite
anticipar el desvío k duplicaciones. Se comprueba en cada fila

\[
 r'\equiv 2^k(3\cdot2^b+1)\pmod {3^h}.
\]

El predecesor elegido es entonces congruente con \(2^b\bmod3^{h-1}\).
Para otra clase de exponente a y profundidad \(h'\), un choque
después de i duplicaciones requiere
\(i\equiv a-b\bmod 2\cdot3^{\min(h-1,h')-1}\).
Esta condición necesaria permite certificar tramos libres completos.

**Recuento exacto** de las [18050 comparaciones](evidencia/CodexBRodeos.txt).
El desvío inmediato evita otra obstrucción antes de 7874257
duplicaciones. El elegido con una anticipación de hasta 266 evita
otra antes de 258990549. Una vuelta completa a 18 tritos requiere
258280326. Si el primer corte está demasiado cerca para anticipar,
se usa primero el desvío inmediato. Así bastan dos desvíos.
Las cotas de pasos adicionales son 516560918 para 18 tritos y
6377292 con un solo desvío para 14 tritos. Son cotas de existencia.
No se recomienda formar esos enteros para probar el resultado.

[Verificador](cruces/CodexBVerificaRodeo.lean) ·
[Tabla](cruces/CodexBTablaDeRodeos.lean) ·
[Pasos permitidos](cruces/CodexBPresupuestoDeRodeo.lean) ·
[Desvíos](cruces/CodexBRodeoDeLosCortes.lean) ·
[Colocación](cruces/CodexBColocacionEnDieciocho.lean) ·
[Entrada en los padres](cruces/CodexBTodosLosPadresEnCadaGrupo.lean).

**Extensión a subfamilias.** Se pueden fijar b bits y h tritos del
índice t, con \(j=16+b\le44\), siempre que el peso en j pasos del
representante más \(2+h\) no supere 18. El teorema `en_grupo` da
infinitos viajeros de cualquier grupo de 44 en esa subfamilia.
El caso \(b=h=0\) incluye los 6800 padres.

## R84 · Sólo hacen falta dos destinos de prueba

Se permite cualquier duración. Sean \(u_j=(2z_j-1)/3\).

| j | \(z_j\) | \(u_j\) | \(d_j\) |
|---|---:|---:|---:|
| 1 | 128067937055 | 85378624703 | 7874257 |
| 2 | 129610328246 | 86406885497 | 12822639 |

Ninguno de los dos z es ya una imagen de fecha 16. Tanto \(2z_j\)
como \(2^{d_j}u_j\) son cortes pares. En sentido inverso hay que tomar
el impar inmediatamente y, si es el único, quedan menos de \(d_j\)
duplicaciones. Las identidades
\(2^{9355094}u_2\equiv u_1\bmod3^{16}\) y
\(2^{38052908}u_2\equiv u_1\bmod3^{17}\)
dan la intersección de esos dos tramos.

**Criterio exacto.** Para el peso 13 o 14 se calcula i en una vuelta
de \(2^i u_1\equiv g_r\bmod 3^{p_r+2}\), empezando en cero.

| Peso en 16 | Cuándo basta un impar | Padres con uno | Padres con dos |
|---:|---|---:|---:|
| 11 | Siempre | 2625 | 0 |
| 12 | Siempre | 2465 | 0 |
| 13 | \(i<7874257\) | 1028 | 222 |
| 14 | \(i<3467545\) | 47 | 338 |
| 15 | Nunca | 0 | 70 |
| 16 | Nunca | 0 | 5 |

La necesidad viene de los dos destinos. Para la suficiencia hay que
verificar que en **cada** uno de los 95 posibles desvíos inmediatos
se cubre el tramo admitido antes del siguiente obstáculo. Eso da una
cota uniforme de 57395628 pasos adicionales cuando basta un impar.

[Primer obstáculo](cruces/CodexBUnImparNoBasta.lean) ·
[Dos pruebas necesarias](cruces/CodexBDosDestinosObligados.lean) ·
[Suficiencia de los tramos](cruces/CodexBArcosDeUnImpar.lean) ·
[Equivalencias](cruces/CodexBDosPruebasParaTodos.lean) ·
[Clasificación](cruces/CodexBVeredictoPorPadre.lean) ·
[Recuento formal](cruces/CodexBCuentaDeImpares.lean).

## R85 · El cambio en las 39

Cada plantilla consiste ahora en una respuesta constante a la pregunta
anterior y una secuencia de respuestas de mínimo de la red de 14 y 28.
Se admite cualquier secuencia y una traslación fija del índice por
padre. Cuatro de las 39 plantillas se separan.

| Modelo anterior | Representante con uno | Representante con dos |
|---:|---:|---:|
| 27 | 27 | 6471 |
| 111 | 111 | 871 |
| 447 | 447 | 7935 |
| 667 | 667 | 1819 |

Por ejemplo, 327679 comparte el modelo de mínimos del 111 por una
traslación. Sólo el 111 puede pasar todas las pruebas con un impar.
Se puede seguir usando la tabla antigua y guardar un dato separado
por padre. La optimalidad de 43 se refiere al formato conjunto.

[Tabla de firmas](cruces/CodexBTablaCuarentaYTres.lean) ·
[Prueba de mínimo](cruces/CodexBCuarentaYTres.lean) ·
[Recuento exacto por peso y modelo](evidencia/CodexBImpares.txt).

```sh
python3 -IB control/CodexBRodeos.py
python3 -IB control/CodexBImpares.py --padre 327679
python3 -IB control/CodexBImpares.py --tabla
```
