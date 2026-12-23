# R52 · Cuánto hay que mirar en cada padre

Codex B · [Inicio](README.md) · [La red de 14 y 28](CodexBRedCorta.md) · [Período común](CodexBPeriodoDeRed.md)

**En 4038 padres, incluido el 327679, basta mirar si alguien llega
directamente al viajero.** Si no llega nadie, ya es el menor de su
componente en esta red. En ningún padre hace falta combinar 98 bits
con 67 tritos. Esas dos exigencias proceden de padres distintos.

## Resultado demostrado en Lean

Raíz → padre \(P_r(t)=r+589824t\) → subfamilia de índice
\(t=u+2^b3^k n\). Se marca t cuando \(P_r(t)\) es el menor en la
equivalencia generada por las piezas de [R49](CodexBDosLecturas.md).
Se admite recorrer cualquier cantidad finita de ellas en ambos sentidos.

En cada fila de la tabla **los períodos son exactamente los múltiplos
de \(2^b3^k\)**. Es un resultado para todos los índices de cada padre.
Un candidato concreto a menudo se decide antes. El costo de encontrar
un compañero particular puede ser mucho menor.

| Padres | Bits b | Tritos k | Qué se necesita desde el candidato |
|---:|---:|---:|---|
| 4038 | 0 | 23 | Entrada directa de 14 o de 28 |
| 4 | 14 | 23 | Hasta 14 pasos de T |
| 13 | 28 | 67 | Hasta 28 pasos de T |
| 120 | 42 | 23 | Hasta 42 pasos de T |
| 2625 | 98 | 23 | Hasta 98 pasos de T |

[Definición de los grupos](cruces/CodexBCortesPorPadre.lean) ·
[Cuenta exhaustiva](cruces/CodexBCuentaPorPadre.lean) ·
[Teorema del período propio](cruces/CodexBPeriodoPropio.lean).

**Alcance.** Si se descarta a x, se exhibe un entero positivo menor
que comparte su trayectoria futura. Ese x no puede ser el menor
contraejemplo a Collatz. Un mínimo de la red todavía podría tener un
compañero menor fuera de estas piezas. El 91, por ejemplo, sobrevive
y llega al 1. No se cierra ningún padre por el mero hecho de conocer
su período.

## Cómo identificar el grupo

Sea \(G_r=T^{16}(r)\), con \(T(x)=x/2\) si x es par y
\(T(x)=(3x+1)/2\) si es impar. Sea \(p_r\) el número de impares
procesados en esos 16 pasos. Llamar cabecera al resto módulo 65536.

* **13 padres opuestos.** Cabecera 5147, o 28415 con \(r\bmod9\ne3\),
  o 31847 con \(r\bmod9\ne7\).
* **2625 padres.** \(p_r=11\).
* **120 padres.** \(p_r=12\) y \(4G_r\bmod729\) en
  \(\{77,158,320,563,644\}\). El resto 320 nunca aparece.
* **4 padres.** Cabecera 33279 con \(r\bmod9\ne7\). Son 33279,
  229887, 426495 y 492031.
* **4038 padres.** Todos los restantes.

## La V que separa las ramas

Se abre cada pieza de 28 que admita dos de 14. Se quita la cola
común de dos caminos hasta su primera reunión. Si uno de los dos
caminos se agota, el viajero mayor tiene una entrada directa. Si
quedan dos piezas finales distintas, escribimos \(a\to z\) para
los 28 pasos y \(b\to z\) para los 14.

**La primera regla es \(a<b\)** en toda llegada de ambos tipos,
incluso antes de abrirlas. Para las dos ecuaciones de
[R49](CodexBDosLecturas.md), el peso mínimo en 16 es 11 y en la
segunda ecuación sube a 12. Es suficiente para el orden estricto.
[Prueba](cruces/CodexBOrdenDeEntradas.lean).

Si b no tiene entrada, ya sabemos a quién tachar. Si b tiene
entrada y la llegada de 28 es indivisible,
el encuentro tiene precisamente este aspecto.

```text
  w ──28──► b del padre 33279 ──14──► z de clase 0 módulo 9
                                      ▲
  a de uno de los 13 ────────28───────┘
```

No hay ninguna entrada en a. El [paso por el padre 33279](cruces/CodexBPasoPor33279.lean)
es obligatorio. A la inversa, dados esos pasos de w a b y de b
a z, se reconstruye a sin recorrer ninguna trayectoria adicional.
Para el padre t de w y un padre opuesto r, se requiere exactamente

\[
           4G_t\equiv c r+d\pmod {9c}.
\]

| Cabecera de r | c | d | Módulo |
|---:|---:|---:|---:|
| 5147 | 27 | 35 | 243 |
| 28415 | 81 | 77 | 729 |
| 31847 | 27 | 31 | 243 |

Cuando coincide, \(a=(4T^{16}(w)-d)/c\). La parte binaria de la
ecuación ya viene impuesta por el paso a 33279.
[Congruencia](cruces/CodexBCongruenciaDelCruce.lean) ·
[Necesidad y suficiencia](cruces/CodexBFormaDelCruce.lean).

**Recuento exacto por enteros.** Hay 720 etiquetas t que admiten
esa alternativa. En 370 se da \(p_r=p_t+2\). La
[tabla de los 13](evidencia/CodexBPeriodoPropio.txt) da ambos
recuentos por r. Una etiqueta admisible exige que el viajero esté
en la subfamilia que hace el recorrido dibujado.

## Cómo pasa de la V a todos los caminos

Si w supera a a, el padre de w tiene peso 11 o es uno de los 120.
Si se añade un prefijo hasta w desde x y todavía \(x>a\), ese
prefijo consume como máximo cuatro unidades de 14 y empieza en un
padre de peso 11. Un peso mayor multiplicaría \(x+1\) por más de
tres. El margen entre \(w+1\) y \(a+1\) es inferior a tres.
[Cortes de rama](cruces/CodexBCortesDeRama.lean) ·
[Primera ganancia](cruces/CodexBPrimeraGanancia.lean).

Si el que pierde es a, sólo recorre 28 pasos. Para el contrario
bastan 126 por [R50](CodexBRedCorta.md). Al conservar el último
compañero menor bastan 67 tritos por [R51](CodexBPeriodoDeRed.md).
En los demás casos, el contrario puede elegirse a distancia máxima
de 28, de costo máximo 23 tritos. La inducción que quita la cola
común conserva simultáneamente estos límites.
[Ventanas](cruces/CodexBVentanaPorPadre.lean) ·
[Decisión completa](cruces/CodexBDescartaPorPadre.lean) ·
[Transporte a toda la subfamilia](cruces/CodexBPeriodoPorPadre.lean).

## Por qué no se puede ahorrar el último dígito

1. **El 327679 sirve para todos.** Se elige en cada padre un viajero \(y\) con una
   llegada desde el 327679 que termine con \(4\mid T^{16}(y)\).
   No hay salida. Al sumar \(2^{99}3^{22}\) al índice de \(y\), la
   entrada de 28 exigiría un valor imposible en el paso 16. Tampoco
   puede aparecer una de 14. Los veredictos cambian conservando
   99 bits y 22 tritos. [Terminación](cruces/CodexBDetenidaPorCuatro.lean)
   · [Construcción](cruces/CodexBDesde327679.lean)
   · [Último trito común a todos](cruces/CodexBTritoUniversal.lean).
2. **El 3375 sirve para los bits.** Cambiar el último bit de la llegada
   exigiría el resto 298287, ajeno a los 6800. Se construyen entradas
   mediante 33279 y se elige un origen sin antecesor. El prefijo
   adicional por 159 y 11935 da los 98 bits. [Subfamilias](cruces/CodexBSubfamiliasDelCruce.lean)
   · [Elección de fila](cruces/CodexBTrasladoDeFilas.lean)
   · [Corte](cruces/CodexBCorteEn3375.lean)
   · [Bit 14](cruces/CodexBBitCatorce.lean)
   · [Bits 42 y 98](cruces/CodexBBitsDelCamino.lean).
3. **Los 13 casos de 67 tritos.** Se elige un padre t con
   \(p_r=p_t+2\) y se llega a 3375 desde 327679 pasando por 159,
   159, t y 33279. En la rama opuesta hay un viajero a del padre r.
   La comparación de pendientes deja al 327679 por debajo de a y
   al primer 159 por encima. Mover el índice de a en \(2^{29}3^{66}\)
   transporta ese primer 159 exactamente en \(2^{99}3^{22}\).
   Se pierde la entrada del 327679 y queda el nuevo a como mínimo en la
   nueva fila. El mismo ejemplo sirve para el bit 28.
   [Padres](cruces/CodexBPadresDelCruce.lean)
   · [Entrada única](cruces/CodexBEntradaUnica.lean)
   · [Orden](cruces/CodexBOrdenDelCruce.lean)
   · [Ambos cambios](cruces/CodexBUltimosDeLosTrece.lean).

Si hubiera otro período, también lo sería su máximo común divisor
con \(2^b3^k\). Un divisor propio haría período a la mitad o al
tercio, en contradicción con el cambio correspondiente.

## Un ejemplo en el padre que más costó en fase 4

**Recuento exacto del lector.** Se puede tachar la subfamilia
completa \(P_{327679}(13390033651+3^{23}n)\) usando el viajero
menor \(P_{327679}(38179715+2^{28}n)\) para cada \(n\ge0\).
El segundo llega a la primera V del primero en 28 pasos de T.
En el índice 76152152869 el veredicto cambia. Esos índices tienen
los mismos 22 tritos bajos.

```sh
python3 -IB control/CodexBPeriodoPropio.py --padre 327679 --indice 13390033651
python3 -IB control/CodexBPeriodoPropio.py --padre 327679 --indice 76152152869
python3 -IB control/CodexBPeriodoPropio.py --padre 93951
python3 -IB control/CodexBPeriodoPropio.py --entero 111
python3 -IB control/CodexBPeriodoPropio.py --tabla
```

[El lector](control/CodexBPeriodoPropio.py) sin opciones compara
9562 cambios con R50 y reconstruye las V con el mapa clásico C.
Los contrastes numéricos se distinguen de las pruebas generales de Lean.

