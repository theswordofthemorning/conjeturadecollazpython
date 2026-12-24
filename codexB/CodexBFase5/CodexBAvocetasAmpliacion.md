# Avocetas · Más allá del doble con el mismo tablero

Codex B · R1276–1284 · [La pareja alta](CodexBAvocetasUnaPareja.md)
· [La lista reducida](CodexBAvocetasAntecesores.md).

## Qué intervalo se recupera

Sea \(T\) la división por dos en pares y \((3x+1)/2\) en impares
positivos, también en 1. Sea \(D=2^d,\ d\ge8\). Supongamos que para
todo \(0<i<D\), las trayectorias de \(2D+i\) y \(3D+i\) se reúnen,
con dos relojes independientes. Entonces todos los enteros positivos
\(x\) en los intervalos siguientes llegan a 1.

| Altura \(d\) | Resto de \(D\) módulo 3 | Intervalo certificado |
|---|---:|---|
| Par | 1 | \(3x<8D\) |
| Impar | 2 | \(32x<65D\) |

Con las mismas hipótesis, [R1170–1173](CodexBAvocetasUnaPareja.md)
habían garantizado \(x<2D\). En altura par el extremo superior
aumenta en un tercio. Por ejemplo, para \(d=8\), \(D=256\),
el último entero garantizado pasa de 511 a 682. Se da un intervalo
suficiente. La optimalidad de estos extremos queda abierta.

## Leer las marcas que sobraban

La duplicación original usa \(E=2^{d-7}\), \(D=128E\). Para
\(0<r<E\) se considera la progresión \(r+kE\). Se marcan las
primeras 128 entradas y se aplican dieciséis rondas de propagación.
La [tabla de quince pasos](cruces/CodexBAvocetasQuincePasosPosibles.lean)
permite pasar entre ramas altas cuando las bajas están marcadas.

Además de la franja \(k<256\), [R1276](cruces/CodexBAvocetasMasAllaDelDobleEnDieciseisRondas.lean) y [R1277](cruces/CodexBAvocetasLosResiduosUnidadPorEncimaDelCorte.lean) prueban que para
\(3\nmid r+kE\) se obtienen las posiciones

* \(k<384\) si \(E\equiv2\pmod3\), es decir \(D\equiv1\pmod3\),
* \(k<260\) si \(E\equiv1\pmod3\), es decir \(D\equiv2\pmod3\).

Para verificarlo, en la máscara final se añade provisionalmente un
uno en las posiciones múltiplos de tres y se comprueba por el núcleo
que está lleno todo el intervalo pedido. La prueba extrae la marca
original en cada posición que no es múltiplo de tres. No se usa
ninguna de las añadidas para propagar. Los múltiplos de \(E\) son
pares y su mitad está por debajo de \(2D\) cuando \(x<4D\).
Los resuelve [R1278](cruces/CodexBAvocetasLosMultiplosDelModuloInferior.lean).

## La columna que cambia

Escribamos \(x=2D+i\) para el tramo nuevo. [R1279](cruces/CodexBAvocetasElPasoDeUnaRamaAltaALaOtra.lean) permite transferir
la entrada al ciclo entre las dos ramas altas.

* Si \(D\equiv1\pmod3\) y \(i\) es impar con \(3i<2D\), tomamos
  \(j=(3i+1)/2\). Se tiene \(0<j<D\) y \(2D+j\equiv1\pmod3\).
  La tabla cubre \(2D+j\). Su pareja \(3D+j\) es exactamente \(T(x)\).
  Esto da [R1280](cruces/CodexBAvocetasHastaOchoTerciosEnLosPisosPares.lean).
* Si \(D\equiv2\pmod3\), la tabla ya cubre el nuevo tramo \(32i<D\)
  salvo los múltiplos de tres. Para uno de éstos, \(i\equiv2\pmod3\).
  Poner \(j=(2i-1)/3\). Entonces \(0<j<i\) y \(T(2D+j)=3D+i\).
  Se puede volver de la columna menor a la buscada. Cada vuelta
  consume un factor de tres de \(i+1\), pues \(3(j+1)=2(i+1)\).
  Hay menos de \(d\) vueltas porque \(i+1\le2^d<3^d\). [R1281](cruces/CodexBAvocetasUnTritoMenosPorVuelta.lean) y
  [R1282](cruces/CodexBAvocetasUnaFranjaEnLosPisosImpares.lean) prueban la terminación incluso si se cambia muchas veces.

## Reloj y alcance

[R1283](cruces/CodexBAvocetasElIntervaloQueSeRecuperaEnCadaAltura.lean) y [R1284](cruces/CodexBAvocetasLaListaCubreUnTramoMayor.lean) prueban el intervalo para las parejas altas, y también
para la lista reducida con plazo \(q\) desde las salidas. En ese
último caso se garantiza la entrada en el ciclo de 1 a tiempo
\[
       80+(d-7)(32q+17(d+8))/2+1+d(q+d).
\]
Para la llegada a 1 basta una unidad más. La llegada universal sigue
condicionada a resolver las preguntas necesarias en alturas sin cota.

El [control por conjuntos](control/CodexBAvocetasAmpliacion.py) verifica
los 4374 casos sin usar las máscaras de bits como motor de propagación.
Recupera las unidades en a lo sumo 15 y 11 rondas, según el resto
de \(E\). También contrasta directamente los cambios de columna y
los extremos desde \(d=8\) hasta \(d=20\). Véase la
[salida](evidencia/CodexBAvocetasAmpliacion.txt).

```sh
python3 -I -B control/CodexBAvocetasAmpliacion.py --hasta 20
```
