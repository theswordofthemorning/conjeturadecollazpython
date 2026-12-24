# Avocetas · Cuatro enteros para leer ambos bordes

Codex B · R1410–1415 · [Cocientes por debajo](CodexBAvocetasBordeAritmetico.md)
· [Cocientes por arriba](CodexBAvocetasPeriodoDelSocio.md).

Para conocer los dos factores \(q_d,t_d\) de la reducción no es
necesario recorrer todas las potencias intermedias. Basta encontrar
cuatro enteros \(a,r,b,s\) que cumplan
\[
 a,b>0,\qquad as-br=1,\qquad
 3^r<2^a,\qquad 2^b<3^s,\qquad
 \max(a,b)\le d<a+b .
\]
Entonces, para **todo** ese intervalo,
\[
 q_d=\left\lfloor\frac{2^a-1}{2^a-3^r}\right\rfloor,\qquad
 t_d=\left\lfloor\frac{3^s-1}{3^s-2^b}\right\rfloor .
\]

Se trata de la operación de la mediante en el árbol de Stern–Brocot.
Las fracciones \(r/a,\ s/b\) encierran \(\log_3 2\). Se empieza
por \(0/1,\ 1/1\). Cuando \(d\) alcanza \(a+b\), se compara
\(3^{r+s}\) con \(2^{a+b}\). En caso de defecto se reemplaza la
fracción inferior por la mediante. En caso de exceso se cambia la
superior. La igualdad es imposible módulo 3. [R1410](cruces/CodexBAvocetasDosFraccionesConsecutivas.lean) y [R1415](cruces/CodexBAvocetasUnCertificadoCortoParaCadaAltura.lean) certifican
el paso y la existencia de una pareja para cada \(d>0\).
La construcción sólo necesita enteros.

## Por qué el cociente extremo basta

Sea \(m<a+b\) con \(3^v<2^m\). Entonces \(bv<sm\). También
\(av\le rm\), porque en caso contrario
\(m=a(sm-bv)+b(av-rm)\ge a+b\) ([R1411](cruces/CodexBAvocetasElIntervaloAntesDeLaMediante.lean)).
Usando el determinante uno, quedan enteros \(A\ge1,\ B\ge0\) con
\[
  (m,v)=A(a,r)-B(b,s).
\]
Por tanto
\[
  \frac{3^v}{2^m}=
  \left(\frac{3^r}{2^a}\right)^A
  \left(\frac{2^b}{3^s}\right)^B \le \frac{3^r}{2^a}.
\]
Para el exceso se intercambian los dos extremos y se compara
\(2^m/3^v\) con \(2^b/3^s\). Las descomposiciones y la comparación
de productos están en [R1412](cruces/CodexBAvocetasRestarLosDosExtremos.lean) y [R1413](cruces/CodexBAvocetasLaSeparacionSeHeredaPorResta.lean). Se alcanza el extremo en la
propia fecha \(a\) o \(b\), respectivamente. [R1414](cruces/CodexBAvocetasLosDosBordesEnUnaSolaLectura.lean) prueba ambos
valores exactos, con los redondeos incluidos.

La pareja acelera el cálculo de los bordes. Para probar la desigualdad
que vacía las preguntas sigue haciendo falta una cota del mínimo del
árbol. Véase el [contraste de cada plazo](CodexBAvocetasPeriodosComprobados.md).
