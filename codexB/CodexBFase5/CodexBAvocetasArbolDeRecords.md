# Avocetas · El árbol de los récords

Codex B · R1332–1341 · [Máximo de una firma](CodexBAvocetasPico.md)
· [Cuántos récords hay](CodexBAvocetasEntropia.md).

Se usa \(T(x)=x/2\) en pares y \(T(x)=(3x+1)/2\) en impares sobre los
naturales, incluido cero para los restos. Sean \(r_d(n)\) los impares
de las fechas \(0,\ldots,d-1\), \(D=2^d\), \(i<D\), \(w=r_d(i)\),
\(M=3^w\), \(y=T^di\). Entre las copias **en este piso** de la firma
\((w,y)\) escogemos sólo el menor índice, si la firma es récord.

**Resultado.** Esos índices forman un árbol binario. La raíz es cero
en altura cero. Los únicos hijos posibles de \(i\) son \(i\) e
\(i+D\). Además se obtiene un criterio exacto para una progresión
infinita. Si \(b\ge\max(1,w)\), se cumple
\[
 i\text{ elegido}\quad\Longleftrightarrow\quad
 \forall k\le d,\ \forall x\in\mathbb N,\quad
      T^kx=T^d(i+Db)\ \Longrightarrow\ x\ge i+Db .
\]
Cuando el índice es elegido, la propiedad de la derecha vale para
**todo** \(b\ge1\). La misma copia no vuelve a competir contra otra
a cada valor de \(b\). El corte temporal \(d\) es esencial.

## Por qué hay un árbol

El multiplicador de un tramo de \(k\) pasos desde \(x\) es
\(3^{r_k(x)}/2^k\). El tramo de \(d\) pasos domina si ningún tramo
de longitud \(k\le d\) que termina en el mismo entero tiene mayor
multiplicador. Se permite \(k=0\).

1. La dominancia para \(i+Db\) equivale, para **cada** \(b\ge0\), a
   que \((w,y)\) sea récord en \(d\). Para peso \(u\le w\), la primera
   altura \(h_u\) del resto de la salida da un rival con precisamente
   ese peso y longitud \(h_u\). Basta reconstruirlo con el cociente
   alto. La comparación es \(3^u2^{d-h_u}\le3^w\). Para \(u=w\)
   obliga a \(h_w=d\). Con esa novedad, un rival de peso mayor en el
   plazo es imposible por recorte ([R1332](cruces/CodexBAvocetasGanarPorLaPendiente.lean) y [R1333](cruces/CodexBAvocetasElMismoRecordEnTodasLasCopias.lean)).
2. Si un prefijo perdiese la comparación, añadir el resto del recorrido
   a ambos tramos conservaría el cociente y la derrota. En particular
   todos los prefijos son [firmes](CodexBAvocetasFirmes.md) por el
   rival de cero pasos ([R1334](cruces/CodexBAvocetasTodoPrefijoDeUnRecord.lean)). El recíproco falla en altura nueve.
3. En caso de igualdad de multiplicadores coinciden el número de
   pasos y el peso, por coprimalidad. Desempatamos a favor del menor
   origen. Comparten el mismo cociente al dividir por \(D\), y el
   desempate también se conserva en los prefijos ([R1335](cruces/CodexBAvocetasLaCopiaMenorDelRecord.lean) y [R1336](cruces/CodexBAvocetasElArbolDeLosIndicesElegidos.lean)).
   Los \(j\) bits bajos de un índice elegido dan el índice elegido
   en altura \(j\). Puede haber varios hijos y también hojas.

## Por qué se estabilizan las copias altas

Escribimos \(n=i+Db,\ Y=y+Mb\). Supongamos elegido \(i\). Si otro
origen \(x\) alcanza \(Y\) en \(k\le d\) pasos de peso \(u<w\),
la dominancia da \(2^{d-k}<3^{w-u}\). También
\[
 \left\lfloor i/2^k\right\rfloor\le\left\lfloor y/3^u\right\rfloor,
 \qquad
 \left\lfloor x/2^k\right\rfloor=\left\lfloor y/3^u\right\rfloor+
                                     3^{w-u}b .
\]
Se obtiene \(x>n\) para \(b\ge1\). Con peso \(w\) basta el desempate
([R1337](cruces/CodexBAvocetasLaVentajaDeUnPesoMenor.lean) y [R1338](cruces/CodexBAvocetasLasCopiasAltasSonLasMenores.lean)).

En el otro sentido, supongamos que \(n\) es mínimo entre los orígenes
que alcanzan \(Y\) en hasta \(d\) pasos. Ninguna de sus primeras \(d\)
visitas puede ser menor que \(n\). Para \(d\le n\), la identidad afín
da \(2^dY\le3^w(n+w)\) por inducción ([R1339](cruces/CodexBAvocetasElErrorDeUnaEntradaSinSocioMenor.lean)). Un rival de peso
\(u\le w\) que gane en multiplicador daría
\[
 Dn\le2^k3^{w-u}(n+w)\le(D-1)(n+w)<Dn
\]
cuando \(n>0\) y \(wD\le n\). La última desigualdad usa la unidad
entera entre multiplicadores tras quitar el factor común. Esto
descarta todos los niveles por encima de \(M\) y la minimalidad
desempata las copias ([R1340](cruces/CodexBAvocetasElSaltoEnteroEntreDosPendientes.lean) y [R1341](cruces/CodexBAvocetasElUmbralDeLasCopiasAltas.lean)).

El criterio admite una lectura concreta. En un índice descartado, cada
\(b\ge\max(1,w)\) ya tiene un socio menor en el plazo. En un índice
elegido, todo socio menor que llegue al destino del corte necesita
más de \(d\) pasos. La órbita puede reunirse con un menor después.
