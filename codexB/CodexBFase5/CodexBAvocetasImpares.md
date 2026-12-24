# Avocetas · Las columnas impares y cuatro excepciones que se repiten

Codex B · R1174–1181 · [Una sola pareja](CodexBAvocetasUnaPareja.md) ·
[Las siete firmas para dos vecinas](CodexBAvocetasSieteFirmas.md).

Sea \(D=2^d\). Las columnas tienen índices \(1\le i<D\). Preguntamos
si se reúnen \(2D+i\) y \(3D+i\) a relojes independientes entre 0 y
\(q\) del atajo \(T\), incluido \(T(1)=2\).

**En cada altura por separado**, basta comprobar esta pareja en los
índices impares y en las siguientes cuatro posiciones que caigan en
el dominio

\[
                 D-2,\quad D-8,\quad D/2-2,\quad D/2-8.
\]

En altura cero el dominio está vacío. Si la prueba pasa, las parejas
altas de *todas* las columnas se reúnen hasta \(q'=\max(q,7)+d\).
Se deduce que todos los positivos menores que \(2D\) llegan a 1
en a lo sumo \(81+16\max(d-7,0)q'\) pasos. Con plazo libre, esta
prueba equivale al tablero completo de [R653](cruces/CodexBAvocetasCobertura.lean) sin huecos en la misma
altura. Véanse [R1179](cruces/CodexBAvocetasTrasladarLaParejaAlta.lean), [R1180](cruces/CodexBAvocetasLasImparesYCuatroMas.lean) y [la propagación](CodexBAvocetasUnaPareja.md).

Si se permiten **cuatro alturas más**, ya bastan las impares sin
excepciones. Reunir sólo las parejas altas de índices impares en
altura \(d+k\), con \(k\ge4\), da las parejas altas de altura \(d\)
con el mismo \(q'\). Por [R1181](cruces/CodexBAvocetasElMargenDeCuatroParaLasImpares.lean), Collatz equivale a esos aciertos
impares en alturas arbitrariamente grandes.

## Cuáles son las excepciones de copia

La firma es \((w,y)\), con \(w\) igual al número de impares en
fechas \(0,\ldots,d-1\) e \(y=T^di\). En fecha \(d\) las ramas
llegan a \(y+3^w p\) para cualquier prefijo \(p\).
Escribimos \(U_w=3^w-1,\ V_w=(3^w-1)/2\).

En cada altura \(d\ge6\), **sólo cinco firmas positivas carecen de
índice impar**. Cuatro tienen peso al menos dos.

| Peso | Salida | Todos los índices de la firma para peso alto | El elegido |
|---|---|---|---|
| \(d-1\) | \(U_{d-1}\) | \(D-2\) | \(D-2\) |
| \(d-2\) | \(V_{d-2}\) | \(D/2-2\) | \(D/2-2\) |
| \(d-3\) | \(U_{d-3}\) | \(D-8,\ D-6\) | \(D-8\) |
| \(d-4\) | \(V_{d-4}\) | \(D/2-8,\ D/2-6\) | \(D/2-8\) |

La quinta tiene peso uno, con salida 2 si \(d\) es par y 1 si es
impar. Las parejas altas al corte son \((8,11)\) o \((7,10)\).
Se tiene \(T^7(11)=8\) y \(T^6(7)=10\). No hay que consultarlas.

Cambian los pesos y las salidas. Se repiten **las distancias**
y la regla de selección. La tabla clasifica copias exactas en
fecha \(d\). No demuestra que esas cuatro reuniones sean lógicamente
indispensables cuando se permiten otros relojes.

## Por qué la lista es exacta

Si falta una copia impar, el índice original es par. Al quitar el
primer paso queda la misma firma en altura \(d-1\). En ella no puede
existir un representante favorable de [R1019](cruces/CodexBAvocetasLasDosColumnasGemelas.lean) porque daría una copia
impar en \(d\). Por [R1008](cruces/CodexBAvocetasLasSieteFirmas.lean) sólo quedan
\(d=w+2k+1,\ y=U_w\) o \(d=w+2k+2,\ y=V_w\) con
\(w=1\) o \(k<3\).

El caso \(k=2,\ w\ge2\) sí tiene copia impar. En [R1174](cruces/CodexBAvocetasUnaFirmaConIndiceImpar.lean) se demuestra

\[
      T^{w+5}(2^{w+5}-15)=U_w,\qquad w_{w+5}(2^{w+5}-15)=w.
\]

Para \(w=2\) se empieza en 113 y se llega a 8. Añadir un bit alto
uno aumenta el peso en uno y conserva la distancia 15 al extremo.
Un paso par más da \(V_w\).

En los casos \(k=0,1\), [R1010](cruces/CodexBAvocetasLasDosOperacionesDelBorde.lean) obliga a quitar sucesivamente el último
impar de \(U_w\) hasta el peso uno. Al índice se le resta en cada paso
una potencia de dos con exponente positivo. Para
peso uno a altura par, [R1011](cruces/CodexBAvocetasUnImparCadaDosPisos.lean) y [R1010](cruces/CodexBAvocetasLasDosOperacionesDelBorde.lean) reducen la altura en dos salvo
el propio índice potencia de dos. El caso inicial se comprueba en
altura 2. Se deduce la paridad de todos esos índices. [R1175](cruces/CodexBAvocetasCuandoTodosLosIndicesSonPares.lean) y [R1176](cruces/CodexBAvocetasCuatroFirmasAltasSinImpar.lean)
dan ambas implicaciones y la existencia. Para obtener la tabla de
posiciones en [R1177](cruces/CodexBAvocetasLasSeisPosicionesSinImpar.lean) se divide por dos el índice y se aplica [R1012](cruces/CodexBAvocetasLasDocePosiciones.lean).
[R1178](cruces/CodexBAvocetasDosDistanciasEnDosExtremos.lean) selecciona una de cada grupo, también en alturas menores.

La misma salida y el mismo peso hacen coincidir cada rama en el
corte. Se traslada la cita con [R1022](cruces/CodexBAvocetasTransportarLosCuatroRelojes.lean). Para copiar a altura \(d+k\)
se anteponen \(k\) pasos pares y se busca un representante impar.
Desde \(k=4\) la única posible obstrucción de peso alto exigiría
\(d=w,\ y=V_w\). Todos los pasos impares dan \(U_w\), imposible.
Para cada \(0\le k<4\), la firma \(U_w\) en altura \(w+3-k\) sí
carece de copia impar en \(w+3\). Ésta es la optimalidad de [R1181](cruces/CodexBAvocetasElMargenDeCuatroParaLasImpares.lean).

**Control.** Las 36 consultas de la tanda se recogen en el
[recibo Lean](evidencia/CodexBCrucesFase5.txt). El [contraste literal](control/CodexBAvocetasCuatroMas.py)
agrupa los índices por sus trayectorias reales y verifica la selección
sin usar las fórmulas de levantamiento. En las
[alturas 1 a 18](evidencia/CodexBAvocetasCuatroMas.txt) no falta
ninguna firma de peso al menos dos.
