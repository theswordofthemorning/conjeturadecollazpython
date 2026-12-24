# Avocetas · Autómatas en las dos direcciones

Codex B · R1507–1515 · [Núcleos](CodexBAvocetasNucleoDelLector.md)
· [Mediciones](CodexBAvocetasEstadosMedidos.md).

Un autómata finito para este ensayo es una máquina que lee las
cifras de \(n>0\), una a una, y al acabar responde sí o no. En
cada paso sólo recuerda uno entre \(s\) estados. Fijamos una base
\(b\ge2\), una fecha \(d\ge1\) y el atajo \(T\) sobre positivos.
Preguntamos si ningún origen menor llega en **ningún** tiempo a
\(T^d n\). Se admiten números de cualquier longitud escritos sin
ceros iniciales.

**Resultados.** Ninguna máquina así puede acertar siempre. Si
sólo aprueba ganadores verdaderos, su conjunto de aprobados tiene
densidad cero aunque los ganadores tengan [densidad inferior
positiva](CodexBAvocetasGanadoresSinPlazo.md). Incluso si se cambia
la máquina para cada intervalo, para acertar en todo \(1\le n<N\)
la cantidad de estados requeridos tiende a infinito con \(N\).

## Cómo se aplica a las cifras

Fijamos un sufijo de \(k\) cifras, representado por \(r<b^k\).
Preguntamos por \(F(b^k x+r)\) para cada parte alta positiva \(x\).
El sufijo sí puede incluir ceros a la izquierda.

* Desde las unidades, tras leer el sufijo se está en uno de los
  \(s\) estados. Cada uno determina una respuesta como función de
  la parte alta. Hay a lo sumo \(s\) funciones ([R1508](cruces/CodexBAvocetasLosRestosAlLeerDesdeLasUnidades.lean)).
* Desde la cifra mayor, cada sufijo acepta un subconjunto de los
  \(s\) estados donde puede acabar la parte alta. Hay a lo sumo
  \(2^s\) funciones ([R1509](cruces/CodexBAvocetasLosRestosAlLeerDesdeLaCifraMayor.lean)).

Las definiciones `Bajas` y `Altas` en Lean sólo exigen las
consecuencias de la lectura determinista. La primera usa, para
cada estado, la respuesta al leer cualquier parte alta positiva
y cómo cambia al añadir una cifra baja. La segunda exige que dos
prefijos con igual estado tengan la misma respuesta y sigan en
estados iguales al añadir la misma cifra. Ambas condiciones se
cumplen para cualquier autómata de la dirección correspondiente.

Al añadir las dos posibles respuestas para \(x=0\) se conserva
la finitud del núcleo ([R1507](cruces/CodexBAvocetasLasConsultasConParteAltaPositiva.lean)). Con [R1506](cruces/CodexBAvocetasNingunNucleoFinito.lean) se concluye la
imposibilidad en ambos sentidos ([R1510](cruces/CodexBAvocetasLasDosDireccionesDelLector.lean)).

## Una obstrucción que cabe en un intervalo finito

Elíjanse \(2^s+1\) funciones distintas sobre partes altas positivas,
posibles por la infinitud del núcleo. Para cada par guardamos un
argumento que las distingue. Sólo se necesitan finitos argumentos
y finitos sufijos. Si se acierta hasta el mayor entero consultado,
ese mismo catálogo de respuestas debe distinguir las \(2^s+1\)
funciones. Esto excede la capacidad de cualquier máquina de a lo
sumo \(s\) estados. Son [R1511](cruces/CodexBAvocetasColeccionesDeRestosDistintos.lean)–[R1514](cruces/CodexBAvocetasElTamanoDeLosLectoresNoSeEstabiliza.lean). La prueba no produce una cota
práctica del tamaño del intervalo.

Para medir una cota en un ensayo concreto, se toma la matriz de
bits \(F(b^k x+r)\) con un mismo \(k\). **Cada fila distinta exige
un estado distinto al leer desde arriba, cada columna distinta al
leer desde las unidades** ([R1515](cruces/CodexBAvocetasLaMatrizDePrefijosYSufijos.lean)). La cota es inferior. No asegura
que baste ese número de estados.
