# La igualdad de dos prefijos bastaría

Codex B · 23 de diciembre de 2026 · R515–521 · [Inicio](README.md) ·
[Un prefijo](CodexBCadaPrefijo.md) · [Los índices de una subfamilia](CodexBPerfilesDeUnaSubfamilia.md) ·
[El orden de los límites](CodexBCopiasHastaElCorte.md)

**Demostrado en Lean.** Se puede elegir cualquier par de prefijos
binarios distintos p, q y preguntar si, al agregarles siempre las
mismas cifras, ambos viajeros responden igual a «¿llega a 1?».
Se admiten ceros iniciales en la continuación y se descartan las
continuaciones enteramente nulas. Basta que exista **un solo par**
que responda igual en todas esas pruebas para que Collatz sea cierta.

**Sigue abierto** demostrar la igualdad para algún par a toda
profundidad. La identidad de dos números individuales, la repetición
del [árbol de 19 pasos](CodexBArbolDeDiecinueve.md) y una tabla completa
hasta un corte finito son afirmaciones diferentes.

## Cómo se lee

Por ejemplo, los prefijos 2 y 3 en binario son 10 y 11. Con la
continuación 001 se comparan 10001 y 11001, es decir 17 y 25.
La comparación se repite con cada cadena admisible.

Sea \(C_x(n)\) la afirmación de que los caminos de n y x se cruzan.
La prueba vale para cualquier x positivo fijo. Definimos

\[
D_x(p,q)\ \Longleftrightarrow\
\forall d\,\forall i,\ 0<i<2^d\ \Longrightarrow\
[C_x(2^dp+i)\Longleftrightarrow C_x(2^dq+i)]
\]

La conclusión exacta
para \(p\ne q\) es \(D_x(p,q)\Longleftrightarrow\mathrm{Collatz}\).
La hipótesis sólo compara un sí o un no. No hace falta mostrar que
dos viajeros con respuesta negativa se juntan entre sí.

## La misma pregunta en base tres

Sea \(E_x(p,q)\) la condición análoga para continuaciones y de w
tritos con \(0<y<3^w\) y \(3\nmid y\). Sólo se usan las terminadas
en 1 o 2. R515–516 prueban que D y E son equivalentes.

Al quitar d bits con T, cada sufijo i distinto de cero da
\(y=T^d i\), \(w=\mathrm{peso}(d,i)\), con \(y<3^w\) y \(3\nmid y\).
Para cada prefijo se tiene \(T^d(2^dp+i)=3^wp+y\). En sentido inverso
se puede fabricar un i a partir de cualquier y permitido. Se repite w
veces la construcción de un antecesor congruente con 1 módulo 3 a
distancia seis y peso uno. Por tanto \(d=6w\) basta.

La exclusión de los sufijos enteramente nulos es importante en el
paso de una base a otra. También lo es que los ceros interiores
cuenten para la longitud.

## Por qué bastaría un par

1. Si D vale, sigue valiendo al agregar cualquier cadena común a
   ambos prefijos. En binario, la continuación no nula que vendrá
   después mantiene el sufijo completo distinto de cero. En ternario,
   el último trito que vendrá después conserva la condición de unidad.
   Por equivalencia se pueden alternar ambas bases. Para
   \(s=2^j3^k,\ 0\le i<s\), vale \(D_x(sp+i,sq+i)\).
2. Supongamos \(q=p+h\), \(h>0\), y leamos \(P(n)=C_x(3n+1)\).
   Basta añadir el trito 1. En toda la ventana \([sp,s(p+1))\)
   resulta \(P(n)=P(n+sh)\).
3. Elegimos dos escalas próximas a y \(a+c\) con \(c>0\) y
   \(a>(p+2h+3)c\). Se obtienen con las casillas de R505. En el
   solapamiento, ir por la copia larga y volver por la corta impone
   el periodo \(ch\) donde quepan ambos extremos.
4. Escribimos \(s_0=ch,\ r=(a+c)p+1,\ U=r+2s_0+1\).
   A alturas arbitrariamente grandes se pueden elegir
   \(A=2^k,\ B=3^w\) con \(B\le A\) y \(AU\le B(U+1)\).
   Las cuatro escalas \(Aa,A(a+c),Ba,B(a+c)\) imponen los periodos
   \(As_0\) y \(Bs_0\) en el mismo intervalo \([Ar,AU)\). El margen
   \(U+1\le a(p+1)\) garantiza que no se salga de las copias.
5. La longitud cubre la suma de ambos periodos. Por restas sucesivas
   se obtiene el máximo común divisor, que es el periodo fijo \(s_0\)
   porque A y B son coprimos. En particular, dos posiciones del
   intervalo \([2^kr,2^k(r+1))\) con igual resto módulo \(s_0\)
   deben responder igual.
6. Si Collatz fallara, [R512](CodexBCadaPrefijo.md) daría en ese mismo
   intervalo y resto las dos respuestas contrarias para toda k
   suficientemente grande. La contradicción concluye la prueba.

## Ejemplo del solapamiento

**Recuento exacto bajo la hipótesis de igualdad.** Con \(p=1,q=2\),
\(a=8,c=1,A=256,B=243\), en los índices 2560 a 3327 se fuerzan
periodos 256 y 243. El grafo construido únicamente con los enlaces
que daría D junta los 768 índices en un grupo. Para \(p=1,q=3\)
los periodos se duplican y quedan dos grupos de 640 índices.
Este cálculo ilustra la deducción condicional. No establece D.
[Control](control/CodexBPerfilesBinarios.py) · [Resultados](evidencia/CodexBPerfilesBinarios.txt).

## Archivos de prueba

- [R515, conversión de sufijos](cruces/CodexBUnSufijoBinarioEsUnSufijoTernario.lean).
- [R516, equivalencia entre las bases](cruces/CodexBLaMismaPreguntaEnDosBases.lean).
- [R517, escalas mixtas](cruces/CodexBLaIgualdadPasaATodasLasEscalasMixtas.lean).
- [R518, periodos en intervalo](cruces/CodexBDosPeriodosEnElMismoIntervalo.lean).
- [R519, solapamiento](cruces/CodexBUnPeriodoDeDosCopiasSolapadas.lean).
- [R520, cuatro escalas](cruces/CodexBLasCuatroEscalasDelPuente.lean).
- [R521, teorema del par de prefijos](cruces/CodexBUnSoloParDePrefijosBasta.lean).
