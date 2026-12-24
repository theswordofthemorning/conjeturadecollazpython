# Avocetas · Ajustar muchas alturas dentro de una misma bajada

Codex B · R1541–1549 · [Subida sin rivales](CodexBAvocetasSubidaSinRivales.md).

Sea \(\lambda=3/2\). Dado \(m\), se pueden elegir \(R,K\) y
\(m\) enteros \(e\ge2\) **distintos**, cada uno con un \(k\le K\),
de modo que
\[
 2^e\equiv1\pmod{3^k},\qquad
            \lambda^R<\lambda^k2^e<2\lambda^R .
\]
En particular \(k<R\). El origen dará \(R\) pasos impares y a
continuación divisiones. Cada \(e\) designa una de esas divisiones.
El tiempo \(k\) será un presupuesto para un socio menor.
La construcción puede producir exponentes muy grandes.

## Un ajuste mediante cocientes cercanos

Para cualquier entero \(M>0\) se pueden elegir \(t,s>0\) con
\(\lambda^s/2^{Mt}\) tan cerca de uno como se quiera. Basta
encerrar cada \(2^{Mi}\) entre \(\lambda^{p_i}\) y
\(\lambda^{p_i+1}\). Los cocientes
\(v_i=\lambda^{p_i}/2^{Mi}\) pertenecen a \([2/3,1]\). Dos de
ellos, con \(i<j\), tendrán cociente tan próximo a uno como se
quiera por compacidad. Entonces \(t=j-i\) y \(s=p_j-p_i>0\),
pues \(2^M>\lambda\). [R1541](cruces/CodexBAvocetasDosRazonesCasiIguales.lean) y [R1542](cruces/CodexBAvocetasAjustarElPasoPorUnMultiplo.lean) usan una subsucesión convergente.

## Una inserción que respeta las anteriores

Mantenemos los valores \(\lambda^k2^e\) y el valor auxiliar
\(\lambda^K\) dentro de un intervalo abierto \((a,b)\) donde
\(0<a\) y \(3b<4a\). Se parte de la lista vacía, \(K=0\) y
\((a,b)=(9/10,11/10)\).

1. Tomamos \(M=2\cdot3^K\). Por inducción elevando al cubo,
   \(2^M\equiv1\bmod3^{K+1}\). Sumar \(Mt\) a todos los
   exponentes \(e\) conserva sus congruencias ([R1543](cruces/CodexBAvocetasLaDivisibilidadQueConservaCadaDescenso.lean)).
2. Elegimos \(t,s\) con
   \(a2^{Mt}<\lambda^{K+s}<b2^{Mt}\) por el ajuste anterior.
   Tras desplazar todos los \(e\), cada peso se ha multiplicado
   por el mismo factor \(2^{Mt}\). Insertamos el nuevo par
   \((k,e)=(K+s,0)\). El cero estaba libre. Se actualiza \(K\)
   a \(K+s\) y se multiplican los extremos por \(2^{Mt}\).
   Se conserva la desigualdad \(3b<4a\) ([R1544](cruces/CodexBAvocetasUnConjuntoDeAlturasCompatibles.lean) y [R1545](cruces/CodexBAvocetasTantasAlturasComoSeQuiera.lean)).
3. Tras \(m\) inserciones se desplazan otra vez todos los \(e\)
   por el \(M\) final, sin añadir otro. Ahora todos son al menos
   dos. Con los extremos nuevos elegimos la primera potencia
   \(\lambda^R>b/2\). Cumple \(\lambda^R\le3b/4<a\), que da
   las dos desigualdades requeridas ([R1546](cruces/CodexBAvocetasUnaPotenciaComunParaTodasLasAlturas.lean)).

[R1547](cruces/CodexBAvocetasLaDobleDesigualdadDelAjuste.lean) las convierte en desigualdades enteras y comprueba que
para \(s<e\) se cumple \(3^k2^R2^s<2^k3^R\).

## Del ajuste a las trayectorias

Fijamos \(E\) al menos tan grande como todos los \(e\). El
[método de los restos](cruces/CodexBAvocetasLaEleccionDeLaBasePorDosRestos.lean)
de [R1548](cruces/CodexBAvocetasLaEleccionDeLaBasePorDosRestos.lean) permite tomar una progresión completa de enteros \(b\)
tan altos como se pida, con
\[
    2^R b\equiv1\bmod3^K,\qquad
    3^R b\equiv1\bmod2^E .
\]
Usamos ahora \(b\) como factor entero del origen. Para
\(n=2^R b-1\), el pico \(3^R b-1\) de la subida queda seguido
por \(E\) divisiones. En todo \(0\le e\le E\),
\(2^e T^{R+e} n+1=3^R b\). Además el rectángulo de plazos
\(R,K\) está libre de encuentros ([R1549](cruces/CodexBAvocetasLaSubidaYLaBajadaElegidas.lean)).
