# Avocetas · El árbol hasta un índice dado

Codex B · R1378–1386 · [Definición del mínimo](CodexBAvocetasPrimerIndice.md)
· [Datos por fecha](evidencia/CodexBAvocetasPrimerIndice.csv)
· [Contraste por origen](evidencia/CodexBAvocetasPrimerIndice.txt).

Usamos \(T(x)=x/2\) en los pares y \((3x+1)/2\) en los impares. En el
piso \(d\), \(w\) cuenta los impares de \(n\) antes de la fecha \(d\)
y \(m_d\) es el menor índice elegido. Se lee de derecha a izquierda
en binario. Para preguntar por un natural de más de \(d\) bits se
usa su resto módulo \(2^d\).

**Para decidir qué \(1\le n\le M\) sobreviven en cada fecha hasta
\(K\), basta seguir los orígenes positivos hasta \(M+\lfloor K/3\rfloor\).**
En el primer piso sin supervivientes entre los \(M\) primeros, se
sabe \(m_d>M\). No hace falta generar el resto del piso.

## El margen exacto que basta

Supongamos firmes todos los prefijos de longitud menor que \(d\).
Con \(w_j\) impares en los primeros \(j\) pasos, eso dice
\(2^j\le3^{w_j}\) para \(j<d\). En la fórmula
\(2^d T^d n=3^w n+E\), cada paso impar en \(j\) añade
\(2^j/3^{w_j+1}\le1/3\) a \(E/3^w\). Por tanto
\[
  2^d T^d n \le 3^w(n+w/3).
\]
Si \(T^k x=T^d n\) y \(3^{w_k(x)}/2^k\ge 3^w/2^d\), la fórmula
afín para \(x\), cuyo sumando es no negativo, da
\(x\le n+\lfloor w/3\rfloor\) ([R1378](cruces/CodexBAvocetasUnTercioPorCadaPasoImpar.lean) y [R1379](cruces/CodexBAvocetasLosRivalesQuePuedenGanar.lean)).

La comparación restringida a \(0\le x\le B\) también se hereda a
los prefijos. Si una llegada mejorase un prefijo, prolongarla por
los mismos pasos mejoraría el recorrido entero. Por inducción, en
la primera fecha en que se pudiera perder, los prefijos anteriores
ya eran elegidos y, por tanto, firmes. Todo rival relevante está
dentro del margen. Esto demuestra el criterio, incluyendo el caso
de empate a favor del origen menor ([R1380](cruces/CodexBAvocetasUnConcursoEnUnIntervaloFinito.lean), [R1381](cruces/CodexBAvocetasUnaFranjaDeUnTercioDelPeso.lean) y [R1382](cruces/CodexBAvocetasLeerElMinimoPorDebajoDeUnTecho.lean)).
El origen cero nunca llega a un destino positivo.

## Dos cálculos independientes

* [Por fechas](control/CodexBAvocetasPrimerIndice.cpp) se mantiene
  en cada destino la mayor puntuación \(3^u 2^{d-k}\) entre las
  llegadas de fecha \(k\le d\), con desempate por el origen menor.
  La propia mejor llegada era elegida entre esos orígenes en su fecha
  y en sus prefijos. Se pueden retirar los perdedores y dejar sus
  llegadas anteriores en la tabla ([R1383](cruces/CodexBAvocetasLaPuntuacionDeCadaLlegada.lean), [R1384](cruces/CodexBAvocetasElMejorDeUnDestinoHastaHoy.lean) y [R1385](cruces/CodexBAvocetasUnicamenteLasLlegadasVivas.lean)). Se comparan
  pesos con el menor \(r\) tal que \(3^r\ge2^{d-k}\), sin logaritmos
  en coma flotante ([R1386](cruces/CodexBAvocetasUnaComparacionDePesosEnteros.lean)). Un [cálculo directo](control/CodexBAvocetasPrimerIndice.py)
  mantiene incluso a los perdedores y usa enteros grandes.
* [Por orígenes](control/CodexBAvocetasPrimerIndiceFirmes.cpp), el
  [verificador](control/CodexBAvocetasPrimerIndiceCotejo.py) sigue
  cada trayectoria sólo hasta que deja de ser firme. Para acreditar
  un mínimo basta probar que sobrevive al **último** piso de su meseta
  y que todos los índices menores que el siguiente mínimo ya han
  perdido al dar el salto. Para la primera comprobación basta buscar
  rivales firmes. Si un rival tuviese un prefijo de multiplicador
  menor que 1, quitarlo mejoraría su puntuación, y el nuevo origen
  seguiría dentro del margen por [R1379](cruces/CodexBAvocetasLosRivalesQuePuedenGanar.lean). La fecha cero tampoco derrota
  a un mínimo firme de fecha positiva. Para la segunda comprobación
  basta exhibir un rival para cada índice que conserve la firmeza.
  Se verifican de nuevo sus llegadas con Python.

## Qué dio

Con \(M=2^{26}=67\,108\,864\) y \(K=1024\) se agotó el intervalo en
la fecha **376**. Los 18 valores sucesivos de \(m_d\) desde \(d=1\)
hasta \(375\) fueron

```text
1  3  7  27  703  35655  270271  362343  401151
1027431  1327743  1394431  6206655  8088063
13421671  26716671  56924955  63728127
```

El último se conserva desde 308 hasta 375. En 376 sólo afirmamos
\(m_{376}>2^{26}\). Cada una de las dos pasadas por orígenes examinó
234 385 114 transiciones. Al dar cada salto, en total 67 108 845
descartes quedaron acreditados por firmeza y [19 por rivales](evidencia/CodexBAvocetasPrimerIndice.txt).
Este contraste acredita **los mínimos y el último límite**. Para las
otras columnas del CSV el cotejo con todas las trayectorias alcanzó
los primeros 400 000 orígenes en un ensayo separado de 165 fechas.

## Reproducción

Desde esta carpeta, en un directorio temporal y con un compilador C++17.

```sh
zona=$(mktemp -d)
prefijo=control/CodexBAvocetasPrimerIndice
g++ -O3 -std=c++17 "$prefijo.cpp" -o "$zona/fechas"
g++ -O3 -std=c++17 "${prefijo}Firmes.cpp" -o "$zona/origenes"
"$zona/fechas" 67108864 1024 4 > "$zona/datos.csv"
cmp "$zona/datos.csv" evidencia/CodexBAvocetasPrimerIndice.csv
python3 -I -B "${prefijo}Cotejo.py" --tabla "$zona/datos.csv" \
    --limite 67108864 --programa "$zona/origenes" > "$zona/testigos.txt"
cmp "$zona/testigos.txt" evidencia/CodexBAvocetasPrimerIndice.txt
"$zona/fechas" 400000 600 > "$zona/chico.csv"
python3 -I -B "$prefijo.py" --limite 400000 --pasos 600 --adicional 331 \
    --cotejar "$zona/chico.csv"
```

El tercer argumento del primer programa ajusta la frontera entre el
vector y la tabla dispersa. Se cotejaron también los extremos 0 y 8
y se ensayó el sanitizador de comportamiento indefinido. Los recuentos
son finitos y externos a Lean. El criterio matemático está formalizado.
