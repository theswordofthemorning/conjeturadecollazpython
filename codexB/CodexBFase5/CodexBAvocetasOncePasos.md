# Avocetas · Once pasos detectan exactamente tres ciclos del reflejo

Codex B · R1124–1131 · [Tabla de periodicidad](CodexBAvocetasPeriodicidad.md) ·
[Período común](CodexBAvocetasPeriodoComun.md).

Para cada **distancia fija \(k\ge1\)** observamos las columnas
\(i=2^d-k\) con \(2^d>k\). Las ramas son \(2^d(p+1)-k\), para
\(0\le p\le3\). Los cuatro relojes pueden ir de 0 a \(d+t\) en el
atajo \(T\), que sigue iterando desde uno. El acierto significa que
las dos parejas de algún reparto se encuentran. Se pide que esto
ocurra en **infinitas alturas**.

Desde \(k\) también se itera \(S\), que en pares divide por dos y
en impares da \((3x-1)/2\). Se escribe \(K_a=S^a k\) y \(w_a\)
para la cantidad de impares de \(S\) en fechas \(0,\ldots,a-1\).

**Clasificación en Lean.** Todas las condiciones de la derecha son
necesarias y suficientes. No se usa el censo externo de mínimos.

| Margen fijo \(t\) | Cuándo hay infinitos aciertos |
|---:|---|
| 0 a 7 | Nunca |
| 8 o 9 | Algún \(K_a=1\) |
| 10 | Algún \(K_a=1\), o algún \(K_a=10\) con \(w_a\) par |
| 11 | Algún \(K_a\) es 1, 5 o 17 |

En cada caso afirmativo hay una progresión aritmética completa de
alturas que aciertan. Por [R1131](cruces/CodexBAvocetasOnceEsElPrimerMargenComun.lean), **11 es el primer margen que sirve
para todas las distancias que llegan a esos tres ciclos**. La distancia
17 atestigua que diez no bastan. La respuesta para cualquier margen
fijo no negativo termina siendo periódica.

## Una comprobación pequeña da la necesidad

El [certificado de dos fechas](CodexBAvocetasPeriodicidad.md) exige
una fecha de acierto de la tabla cuya distancia \(K_a\) esté dentro
de un ciclo de \(S\). Por [R1121](cruces/CodexBAvocetasElCuartoDeLaEscalaBinaria.lean) debe cumplir \(4K_a\le2^t\).
Para \(t\le11\) basta revisar hasta 512. Con el control de descenso
de [R1124](cruces/CodexBAvocetasLosCiclosDeLasPrimerasFases.lean)–[R1125](cruces/CodexBAvocetasLasTresListasDelReflejo.lean), el núcleo de Lean prueba que allí toda órbita
periódica vuelve en 33 pasos. Los únicos valores positivos de ese
intervalo que vuelven en 33 pasos son los quince de
[estos tres ciclos](CodexBAvocetasPeriodoComun.md). Cada uno visita
1, 5 o 17 en los diez pasos siguientes, contando la fecha inicial.

Para \(t=10\) se evaluaron en Lean los catorce valores distintos de
1 y las 256 fases de \(w_a\). Sólo funciona la pareja de datos
\((K_a,w_a\bmod256)=(10,72)\) ([R1129](cruces/CodexBAvocetasUnaFaseFueraDelUno.lean)). En esa fase la tabla de
nueve pasos falla. La tabla del uno con siete pasos falla en todas
las fases. El argumento de [R1130](cruces/CodexBAvocetasDeSieteANuevePasos.lean) usa que para la misma distancia
reflejada y el mismo peso el acierto en la tabla se conserva al
aumentar el margen. Para comparar las dos tablas usa un único
representante válido en ambas. El resultado se extiende a \(t<3\)
por monotonía del plazo real.

## Fases que siempre se pueden alcanzar

Si \(K_a=x\) y \(S^r x=x\) con \(b\) impares en la vuelta, después
de \(n\) vueltas se tiene \(K_{a+rn}=x\) y \(w_{a+rn}=w_a+nb\).
El peso importa módulo \(2^{t-2}\). Cada fila siguiente exhibe
una fase verificada por el núcleo en [R1126](cruces/CodexBAvocetasElegirElPesoEnUnCiclo.lean)–[R1128](cruces/CodexBAvocetasOncePasosDetectanLosTresCiclos.lean).

| \(x\) | \(r\) | \(b\) | Margen \(t\) | Fase que sirve | Condición de acceso |
|---:|---:|---:|---:|---:|---|
| 1 | 1 | 1 | 8 | 30 módulo 64 | Todas |
| 10 | 3 | 2 | 10 | 72 módulo 256 | Peso par |
| 10 | 3 | 2 | 11 | 35 módulo 512 | Peso impar |
| 41 | 11 | 7 | 11 | 49 módulo 512 | Todas |

Desde 5 se llega a 10 en dos pasos. Desde 17 se llega a 41 en
cinco. Para la última fila \(439\cdot7\equiv1\pmod{512}\).
Las vueltas se pueden repetir y [R1115](cruces/CodexBAvocetasDosAciertosConUnaDistancia.lean) convierte cada testigo de la
tabla en infinitos aciertos reales. Así se prueba la suficiencia.

## Cuantificadores pendientes

[R1128](cruces/CodexBAvocetasOncePasosDetectanLosTresCiclos.lean) demuestra que exigir esos aciertos con \(t=11\) para **cada**
distancia fija equivale a que todas las órbitas positivas de \(S\)
entren en alguno de los tres ciclos. Queda abierto ese enunciado
sobre \(S\). Tampoco se deduce que se pueda elegir **la misma altura**
para todas las distancias de un tablero. [R653](cruces/CodexBAvocetasCobertura.lean) exige esa simultaneidad
en tramos de largo fijo y admite variar el plazo con la altura.
