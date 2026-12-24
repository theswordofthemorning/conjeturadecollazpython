# Avocetas · La matriz de un solo reloj

Codex B · [Pregunta original de plazos](CodexBAvocetasPlazosUniformes.md)
· [Un solo origen](CodexBAvocetasUnSoloOrigen.md)
· [Lector por intervalos](CodexBAvocetasLectorEntero.md).

Para cada \(H\ge1\), [R1960](cruces/CodexBAvocetasUnTableroBooleanoParaLaExistenciaDePlazosUniformes.lean) da una decisión booleana de `Plazos H`.
Cada casilla sólo compara la visita final y el peso total. No hace
falta un origen gigantesco por encima del borde ni probar un tiempo
de espera con trayectorias abiertas.

## Construcción

Sea \(M=H-1\), \(m_i=\lceil i\log_3 2\rceil\) y
\(f_i=\lfloor i\log_3 2\rfloor\). El mapa es \(T(x)=x/2\) en pares
y \(T(x)=(3x+1)/2\) en impares. La palabra central de largo \(2M\)
es la de pesos acumulados

\[
 W_t=\begin{cases}
 f_M-f_{M-t},&0\le t\le M,\\
 f_M+m_{t-M},&M\le t\le2M .
 \end{cases}
\]

[R1955](cruces/CodexBAvocetasUnaSolaTrayectoriaDeLargoDobleParaTodasLasFases.lean) extrae todos los perfiles necesarios de esa palabra. [R1958](cruces/CodexBAvocetasEscribirUnaPalabraDePesosConUnBitPorPaso.lean) y
[R1959](cruces/CodexBAvocetasUnOrigenExplicitoParaLaTrayectoriaDoble.lean) dan su único representante \(u<2^{2M}\). Se arranca con cero.
En la posición \(t\), si el bit de paridad de la visita difiere de
\(W_{t+1}-W_t\), se agrega \(2^t\) al origen en construcción.
Esto invierte el bit de esa visita y conserva los anteriores.

* Usar las filas \(0\le i\le M\) con \(i+1\) activa. La entrada de
  la fila es \(z_i=T^{M-i}u\bmod 2^M\).
* Usar las columnas \(j\equiv4\bmod6\) con \(8j\le3M\).
* Marcar la casilla si simultáneamente
  \(T^M z_i=T^M(z_i+j)\) y \(w_M(z_i)=w_M(z_i+j)\).

**Una sola marca equivale a la existencia de plazos uniformes con
reloj rival \(H\)**. Por [R1956](cruces/CodexBAvocetasAritmeticaDeUnSoloRelojEnLaTrayectoriaDoble.lean) y [R1957](cruces/CodexBAvocetasUnaMatrizDeIgualdadesDecideTodosLosPresupuestos.lean) el examen es exacto incluso
sin comprobar el orden de los pesos intermedios. Si se ampliara la
pregunta a cualquier \(j\equiv1\bmod3\), sin tope, la existencia de
alguna marca seguiría siendo equivalente. No se exige que el testigo
sea el mismo en los dos exámenes.

## Razón de la reducción

Al elegir el mayor inverso de un caso afirmativo se obtiene una fila
\(i\) como en [R1952](cruces/CodexBAvocetasEnElMayorInversoEmpiezaLaGuiaDirecta.lean). Su prefijo coincide por [R1955](cruces/CodexBAvocetasUnaSolaTrayectoriaDeLargoDobleParaTodasLasFases.lean). El encuentro se
traslada y se prolonga hasta \(M\). Para la vuelta se toma la fase
de esa fila y se reproduce el encuentro en un representante alto
de los dos perfiles por [R1953](cruces/CodexBAvocetasUnaDistanciaProduceUnEncuentroEnElUltimoPasoDelRival.lean). El reloj rival es \(M+1\).

El número de casillas antes de filtrar filas y columnas es a lo sumo
\((M+1)(1+\lfloor3M/8\rfloor)\). Cada casilla se comprueba con dos
trayectorias de \(M\) pasos. La familia de pruebas está indexada por
\(H\). Falta decidir si alguna tabla da una marca.

## Contraste

[Programa](control/CodexBAvocetasMatrizDeUnReloj.py)
· [Resultados](evidencia/CodexBAvocetasMatrizDeUnReloj.csv).

```sh
python3 -I -B control/CodexBAvocetasMatrizDeUnReloj.py --largos 0 1 2 3 4 5 6 7 8 9 10 11 12 16 24 32 33 34 44 64 96 128 192 256 384 512 --directo 9 --salida /tmp/doble.csv
cmp /tmp/doble.csv evidencia/CodexBAvocetasMatrizDeUnReloj.csv
```

No hubo marca admisible en los 26 largos medidos. Hasta \(M=9\)
se comparó además cada menor y cada instante del rectángulo con
un origen real por encima del borde. En \(M=512\) se comprobaron
6 080 casillas. Como control positivo se ensayó además la columna
\(j=6\), que no satisface la condición de resto. En \(M=33,\ i=10\)
los orígenes 2 562 689 529 y 2 562 689 535 llegan a 3 120 703 355 con
21 impares. La columna de control no se cuenta entre las admisibles.
