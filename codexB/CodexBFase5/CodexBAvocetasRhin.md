# Avocetas · Las dos ramas bajas de cada récord

Codex B · R1370–1377 · [Árbol](CodexBAvocetasArbolDeRecords.md)
· [Filas sin hipótesis externas](CodexBAvocetasFilasDeRecords.md).

Usamos \(T(x)=x/2\) en pares y \((3x+1)/2\) en impares. Dos naturales
son idénticos, \(a\sim b\), si sus trayectorias se reúnen, aun en
fechas distintas. En el piso \(d\) ponemos \(D=2^d\). Para cada
índice elegido \(i<D\), sean \(w\) su número de impares antes del
paso \(d\), \(M=3^w\) e \(y=T^d i\).

**Basta una sola pregunta por récord de peso positivo en cada piso.**
\[
       y+M\sim y \qquad\text{o, equivalentemente,}\qquad i+D\sim i .
\]
La equivalencia se prueba por la fórmula afín ([R1375](cruces/CodexBAvocetasUnaPreguntaPorRecord.lean)). Para cada
\(h\), todas las preguntas de los pisos \(0\) a \(h\) son
equivalentes a que todo \(0<n<2^{h+1}\) alcance el uno. En
consecuencia, todas las preguntas en todos los pisos equivalen a
Collatz. Siguen siendo infinitas. Para interpretar la formalización
hay que precisar la entrada aritmética.

## Qué se ha verificado

* Lean prueba esa equivalencia **hasta \(h=127\)** sin hipótesis.
  No se han verificado aquí las llegadas de todos los enteros del
  intervalo. Para \(m\le127\), [R1370](cruces/CodexBAvocetasLaDistanciaEntreDosPotencias.lean) comprueba en el núcleo
  \(3^r<2^m\Rightarrow 3^r+r\le2^m\). Basta el mayor exponente
  admisible para cada \(m>0\).
* Para todo \(h\), Lean prueba la implicación desde una cota de
  [Georges Rhin (1987), p. 160, (7)](https://doi.org/10.1007/978-1-4757-4267-1_11),
  también recogida por [M. Waldschmidt, `12, p. 12-4](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf#page=106).
  El [cotejo del laboratorio](../../depuracion/cst20260930/revision_rozier_20261016/REVISION.md)
  registra la fórmula. Usamos sólo \(m\ge128,\ 0\le r<m\) y
  \(\lvert m\log 2-r\log 3\rvert\ge m^{-13,3}\).
  **La demostración de esa cota publicada queda fuera de Lean.**

Si \(3^r<2^m\), la desigualdad \(\log t\le t-1\) da
\(3^r\le(2^m-3^r)m^{14}\) ([R1371](cruces/CodexBAvocetasLaHipotesisDeRhinParaElCorte.lean)). Con \(2m^{15}\le2^m\) para
\(m\ge128\), la diferencia debe ser al menos \(r\), pues \(r<m\)
([R1372](cruces/CodexBAvocetasDelLogaritmoALaBrecha.lean)). Esto completa la misma desigualdad entera en todas las
alturas.

## Cómo se elimina la fila de pruebas

Un rival de \(n=i+Db\) llega al mismo destino en \(k\le d\) pasos
con peso \(u\le w\). Si su multiplicador es mayor, entonces
\(c=2^k3^{w-u}<D\). Con \(m=d-k,\ r=w-u\), la diferencia anterior
da \(D-c\ge w\). En efecto, \(2^m-3^r\ge\max(1,r)\) y
\(2^k\ge k+1\ge u+1\) ([R1373](cruces/CodexBAvocetasElPesoAbsorbidoPorLaDiferencia.lean)).

Si \(b\ge1\) y \(n\) es mínimo entre todos los orígenes con ese
destino en hasta \(d\) pasos, [R1340](cruces/CodexBAvocetasElSaltoEnteroEntreDosPendientes.lean) da \(Dn\le c(n+w)\). Esto es
imposible pues \(n\ge D>c\) y \(c+w\le D\). La comparación de
los pesos \(u\le w\) ya basta para certificar el récord y se
desempata por menor origen. Así, la equivalencia de [R1341](cruces/CodexBAvocetasElUmbralDeLasCopiasAltas.lean) rige
desde **la primera copia alta**, \(b=1\) ([R1374](cruces/CodexBAvocetasUnaSolaCopiaAltaBasta.lean)).

Si el primer entero que no llega a 1 estuviese en \([D,2D)\),
sería mínimo para su destino. Su resto \(i\) sería elegido, positivo
y de peso positivo. La pregunta del récord lo uniría con \(i<D\),
que sí llega a 1. A la inversa, la llegada a 1 en ese intervalo y
en el anterior une cada pareja. [R1376](cruces/CodexBAvocetasElPrimerHuecoTieneQueSerUnRecord.lean) prueba el escalón y [R1377](cruces/CodexBAvocetasLasDosRamasBajasDeCadaRecord.lean)
el prefijo y el paso global.
