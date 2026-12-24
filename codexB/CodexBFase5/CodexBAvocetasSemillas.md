# Las 110 semillas y la prueba de repetición

[Avocetas](CodexBAvocetas.md) · [Qué se sabe de la exhaustividad](CodexBAvocetasCuatro.md) ·
[Control](control/CodexBAvocetasCuatro.py) · [Salida](evidencia/CodexBAvocetasCuatro.txt).

## Qué se reconstruye

Sean \(V_i=8+18i,\ 0\le i<2^d,\ N_p=V_i+18\cdot2^d p\).
Cada cita usa dos relojes del atajo \(T\) de 0 a \(d+5\). Se exigen
dos citas que particionen los cuatro prefijos \(0,1,2,3\).
Cada código de esta nota determina un único par \((d,i)\) con esa propiedad.
Se pueden recuperar los cuatro relojes propagando las citas de los tres
orígenes de [R785](cruces/CodexBAvocetasLosTresOrigenes.lean). No hay hipótesis de llegada a 1 en esta prueba.

| \(K,w,x\) | Entradas en la fecha \(d+1-K\) | Dos igualdades, con relojes relativos a esa fecha |
|---|---|---|
| \(0,0,1\) | \(1,10,19,28\) | \(T^3(1)=T^4(10)\) y \(T^4(19)=T^3(28)\) |
| \(1,0,4\) | \(4,22,40,58\) | \(T^5(40)=4\) y \(T^5(58)=T^2(22)\) |
| \(2,2,152\) | \(152,476,800,1124\) | \(T^6(1124)=476\) y \(T^6(800)=T^2(152)\) |

En los dos primeros casos \(V_i=2^{6t+3}\). El índice es
\((2^{6t+3}-8)/18\). Las profundidades son \(6t+2\) y \(6t+1\)
respectivamente. Es la lista exacta de potencias posibles porque el orden
de 2 módulo 9 es 6 y \(2^3\equiv8\pmod9\). Véase [R804](cruces/CodexBAvocetasDosSemillasDePotencias.lean).

## Los dos impares

En el tercer caso se pide \(T^{d-1}V_i=152\) con dos impares antes de esa fecha.
Al retirar el primer paso par queda \(X=4+9i\). Su palabra de paridades
consta de \(a\) pares, un impar, \(b\) pares, un impar y \(c\) pares.
Todos los parámetros son enteros no negativos. La fecha de la columna y su
índice se obtienen de

\[
d=a+b+c+4,\qquad
i=\frac{152\cdot 2^{a+b+c+2}-36-3\cdot 2^a-2^{a+b+1}}{81}.
\]

El numerador es positivo. La divisibilidad por 81 es necesaria y suficiente.
Para ver la suficiencia, al llegar al primer impar y dar ese paso, el
valor siguiente es \(z=(3X+2^a)/2^{a+1}\). La ecuación garantiza que
\(2^{a+1}\mid3(3X+2^a)\) y por tanto que \(z\) es entero.
También obliga a \(X/2^a\) a ser impar. Repetir con \(z,b\) da el
segundo impar y deja \(c\) divisiones para llegar a 152.
La equivalencia está en [R797](cruces/CodexBAvocetasLaFechaDelPrimerImpar.lean), [R798](cruces/CodexBAvocetasLasTresTandasDePares.lean) y [R799](cruces/CodexBAvocetasIndiceDeLaTerceraFamilia.lean).

### Cómo generar los códigos

Elegir \(0\le u<6,\ 0\le v<18\). Consultar la lista de giros y luego la
fila, ambas indexadas desde cero.

```text
giros = [0, 10, 6, 4, 12, 16]
fila  = [0, 22, 6, 34, 48, 10, 18, 4, 24, 16, 12, 46, 36, 40, 42, 52, 30, 28]
a = u + 6r
b = v + 18s
c = fila[(v + giros[u]) mod 18] + 54t
```

Las tres repeticiones \(r,s,t\) son libres e independientes en \(\mathbb N\).
El número de semillas de peso dos es \(6\cdot18=108\).
Con \(r=s=t=0\), la mayor profundidad es 78 y se alcanza en
\((u,v,c)=(5,17,52)\). Los períodos se justifican multiplicando la
ecuación módulo 81 por \(2^6\), \(2^{18}\) o \(2^{54}\).
Al alargar \(a\) queda fijo el término 36 y \(81\mid36(2^6-1)\).
Al alargar \(b\) queda fijo \(36+3\cdot2^a\) y \(27\mid2^{18}-1\).
Para \(c\) se usa \(81\mid2^{54}-1\). Los tres multiplicadores son
invertibles módulo 81. [R800](cruces/CodexBAvocetasSeisDieciochoYCincuentaYCuatro.lean) y [R801](cruces/CodexBAvocetasCientoOchoSemillas.lean) comprueban el transporte y las
\(6\cdot18\cdot54\) opciones reducidas.

Si dos códigos dieran el mismo \((d,i)\), coincidirían los números
\(2^a(3+2^{b+1})\). Su parte impar fija \(b\), su valuación binaria fija
\(a\) y la fecha fija \(c\). El peso separa las dos familias de potencias
de la tercera. [R802](cruces/CodexBAvocetasNoHayDosCodigos.lean), [R803](cruces/CodexBAvocetasElCodigoCompletoDeLosDosImpares.lean), [R805](cruces/CodexBAvocetasLasCientoDiezSemillas.lean) y [R806](cruces/CodexBAvocetasNingunaSemillaSobra.lean) dan inyectividad, rango y
suficiencia. El número 110 es el tamaño de este catálogo. No se afirma
minimalidad entre posibles métodos de codificación.

## Una predicción que se puede refutar

Para \(d=j+2\), las firmas se miden en la misma fecha \(j+1=d-1\)
sobre \(V_i\). Son \((0,4),(0,8),(2,152)\) en el orden peso y destino.
Si \(F(j,w,y)\) cuenta los índices con \(T^j(4+9i)=y\) y peso \(w\),
el número predicho es

\[
P_j=F(j,0,4)+F(j,0,8)+F(j,2,152).
\]

Por la [ley de los conteos](CodexBAvocetasConteo.md), [R793](cruces/CodexBAvocetasTresFirmasEnUnaFecha.lean) y [R794](cruces/CodexBAvocetasCincuentaYCuatro.lean),
\(P_{j+108}+P_j=2P_{j+54}+54\) para **todo** \(j\ge0\). Las primeras
108 cifras figuran en la salida del control. Cualquier columna adicional
aumenta el total real. No puede compensarse con una pérdida de las
familias conocidas.

Multiplicar todas las entradas de una columna por 64 equivale a
\((d,i)\mapsto(d+6,64i+28)\). Se conservan las citas y, desde
\(d=2\), la pertenencia o ausencia de cada una de las tres firmas.
Una excepción adicional se repite en su fase para siempre, por [R795](cruces/CodexBAvocetasLaCuartaSeRepite.lean).
Por eso [R796](cruces/CodexBAvocetasSeisConteosSeguidos.lean) prueba que la exhaustividad equivale a ver **seis conteos
consecutivos correctos arbitrariamente arriba**. La clasificación en
las primeras profundidades y la existencia de un origen tardío se
separan mediante [R792](cruces/CodexBAvocetasOSiempreExcepciones.lean).

El control independiente comprobó los índices generados por 15 311
reconstrucciones de peso dos hasta \(d=172\). Esto verifica la fórmula
de generación y la predicción. La búsqueda de familias adicionales tiene
primer corte en \(K=64\). [R807 y la continuación](CodexBAvocetasDoce.md)
refutan la exhaustividad y muestran dónde empiezan a faltar columnas.
