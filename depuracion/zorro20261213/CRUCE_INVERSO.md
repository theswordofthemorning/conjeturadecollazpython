# Tritonas · Cobertura cuando crece la longitud del prefijo

14 de diciembre de 2026 · [Progresiones](PROGRESION.md) · [Reconstrucción](POTENCIAS.md) · [Recorrido](RECORRIDO.md)

En las potencias de dos, la densidad límite que se obtiene fijando primero d y ampliando luego su cota **también es la densidad natural de una selección con d libre**. Basta limitar la longitud del prefijo del testigo o el número de impares de ese prefijo, con límites que crecen logarítmicamente. Esa densidad es menor que 860 por mil millones de índices k. La cobertura sin ninguna restricción de longitud o peso sigue abierta.

## Enunciado y dominio

T divide al par por dos y lleva el impar a (3n+1)/2 en los positivos, aun después de 1. Para k≥1 se toma H=2k+1. Una mejora de la pareja de 2ᴴ encuentra los sitios 1 y 1+3^(k+1), en cualquier orden, partiendo de (z,3z+2) con z positivo y 3∣z+1 en una fecha j<H o en j=H con z<2ᴴ.

En el camino desde el miembro v que alcanza 1+3^(k+1), t es el número de pasos hasta consumir el último impar que deja k+1 impares por delante. Escribimos r para el peso de ese prefijo, l=j−t y d=2k−l. Los pesos cuentan entradas impares. Por [el criterio de reconstrucción](POTENCIAS.md#la-condición-exacta),

    Tᵗv = 2ˡ+w,    w>0,    Tˡw=1,    peso_l(w)=k+1,    1≤r≤t≤d+1.

Sea δ_B la densidad natural de los k con alguna mejora de d≤B y δ su límite creciente, que existe por [la periodicidad final](PROGRESION.md#todo-límite-fijo-da-un-período-final). En todo el texto el denominador de una proporción hasta X es el número de índices 1≤k≤X.

**Resultado.** Cada una de las cuatro selecciones siguientes tiene densidad δ. En cada índice basta la existencia de un testigo admisible.

| Selección | Restricción sobre el testigo |
|---|---|
| Longitud | t≤(17/10) log₃ k |
| Peso | r≤(137/125) log₃ k |
| Unión | Cualquiera de las dos condiciones anteriores |
| Defecto | d≤(17/10) log₃ k |

Además,

    19348/3³⁶ ≤ δ < 860/10⁹.

La cota inferior viene de [2396 progresiones con d≤59](PESO_POTENCIAS.md#certificados-de-suficiencia). Las cuatro condiciones pueden dejar fuera testigos distintos. La igualdad de densidades se debe a que sus diferencias sólo aportan densidad cero. La falta de mejora no indica divergencia.

## Por qué sirve un cruce inverso

El exceso de impares sobre pares en el tramo de w es d+2. Todas las llegadas desde un mismo w a 1 tienen el mismo exceso, ya que se diferencian en vueltas por 1,2. En particular **w determina d** cuando aporta un testigo. También w+2ᵈ≡2 módulo tres porque el último paso del prefijo fue impar y l tiene la paridad de d.

Usamos la [comparación de pesos](POTENCIAS.md#por-qué-hacen-falta-diez-factores-de-dos) con p el peso del otro recorrido a j, D=r+1 o r−1 según el orden y C su desviación. Se puede sustituir t por r en el factor (3/2)ᵗ de la cota de |C|. En efecto, el término aditivo A del prefijo satisface A≤2ᵗ(3/2)ʳ y 3ʳ≤2ᵗ(3/2)ʳ. Por tanto |C|≤3(3/2)ʳ·2ᵗw≤3(3/2)ʳ·2ʲ/3^(k+1). En el caso p<D, los exponentes del producto son a lo sumo D−1≤r. De nuevo,

    2·3^(k+1) ≤ 3(3/2)ʳ ∏_{i=1}^r(1+3ⁱ),    luego    2k+1 < (r+1)².

Así, en las cuatro selecciones, salvo un tramo finito, todo testigo es proporcional, p=D. Lo mismo sucede para B fijo. En adelante sólo hace falta tratar el caso proporcional.

Allí w≤(3/2)ʳ y A>2ᵗw. La primera cota sale de la [cota de w](PROGRESION.md#cómo-se-encontraron-y-agotaron-los-patrones-de-d-pequeño). La segunda es la positividad de c=A−2ᵗw. En el orden v=3u+2 se tiene c≥3ʳ−2^(r+1), positivo para r≥2. Si r=1, el único impar es el último y c=2^(t−1)(1−2w)<−1, incompatible con c≥−1 porque w≥2. En el otro orden c≥3ʳ−2^(r−1)>0.

Leer en sentido inverso el prefijo, empezando en el sitio 2ˡ+w. Sea y el valor auxiliar que parte de w y sigue las mismas elecciones inversas. El antecesor par lleva y a 2y, el impar a (2y−1)/3. Si en los primeros s pasos inversos las posiciones impares son 1=m₁<…<m_q≤s, numeradas desde uno, entonces

    A_s = Σ_{i=1}^q 3^(i−1) 2^(s−m_i),
    y_s = (2ˢw−A_s)/3^q,    sitio físico = (2^(l+s)+2ˢw−A_s)/3^q.

Se tiene A_t=A y el camino auxiliar termina por debajo de cero. En particular alcanza y≤3.

### Peso de una rama

Fijados w y la palabra inversa de longitud s que contiene q≥1 impares, la integridad del sitio físico en el corte requiere una sola clase posible de k módulo 3^(q−1). Si dos índices difieren en n, al restar las ecuaciones se obtiene 3^q∣2^(l+s)(4ⁿ−1). El orden de 4 da 3^(q−1)∣n. Son `orden` y `unaClase` de [RestoCruce.lean](RestoCruce.lean).

El primer paso es impar y fija el resto ternario de w. A partir de ahí una elección par conserva el peso de la rama y una impar lo divide por tres. La suma de los pesos de las ramas detenidas en su primer cruce da una cota superior para la densidad de su unión a toda profundidad finita. Las ramas pueden cubrir los mismos índices.

### Potencial de la primera entrada en y≤3

Para cada y≥0 sea F(y)=121/(2y+5)². En y≤3 vale F(y)≥1. Para y>3 se tiene

    F(2y) + F((2y−1)/3)/3 ≤ F(y).

Al quitar denominadores, con a=y−3, la diferencia de productos es 93+3584a+1360a²+128a³. Desde un sitio y>3 ambas continuaciones son positivas. Por inducción en la profundidad, la suma de pesos detenidos antes del tope o en él es a lo sumo F(y). En [CruceInverso.lean](CruceInverso.lean), `masa n a b` es el numerador sobre 3ⁿ para y=a/b. El teorema `inicial` aplica el resultado después del primer paso impar. Para w fijo se obtiene la cota uniforme

    F((2w−1)/3) = 1089/(4w+13)².

## Cota numérica del límite

Para B fijo el árbol de cada w tiene profundidad a lo sumo B+1 y w≤(3/2)^(B+1), salvo el tramo inicial de índices que no afecta la densidad. Se suman sólo un número finito de coberturas. El resultado se puede acotar independientemente de B del modo siguiente.

1. Hasta d=33, usar la densidad 5/3³⁰.
2. Con d≥34 y w≤60000000, conservar sólo los w cuyo exceso da d, con w+2ᵈ≡2 módulo tres y w≤(3/2)^(d+1). El [control](control_reserva.py) resuelve cada w al llegar a un entero menor ya tratado. Quedan 15330 valores. La suma de sus cotas, redondeando cada una hacia arriba en unidades de 10⁻²⁴, es a lo sumo 103565754706821121/10²⁴.
3. Con w>3L, L=20000000, el resto ternario excluye w≡2. Para w=3i+1 o 3i+3, i≥L, usar 4w+13≥12(i+1). La cola es a lo sumo 2178/(144L)=121/160000000 por comparación con la integral de x⁻².

[Las tres partes](evidencia_reserva.txt) suman menos de 860/10⁹. La cota pasa a δ al tomar el límite de las densidades finitas. Aún hace falta justificar su uso cuando el plazo varía con el índice.

## El paso a plazos crecientes

Para cada B fijo los testigos con d≤B satisfacen finalmente cualquiera de las cuatro reglas. Esto da densidad inferior al menos δ. Para la cota superior basta tratar la unión de las reglas de longitud y peso, pues d≤(17/10) log₃ k implica r≤t≤(17/10) log₃ k+1. Se admitirá esa unidad adicional en la longitud.

Fijar Y≥1. Los w≤Y que llegan a 1 tienen un conjunto finito de valores de d. Su contribución a la densidad superior está acotada por algún δ_B≤δ. No se presupone que todos los w alcancen el ciclo.

Para w>Y y un intervalo 1≤k≤X tomar

    Q = 1+⌊log₃ X⌋,    T₀ = 1+⌊(17/10) log₃ X⌋,    R = ⌊(137/125) log₃ X⌋.

**Cruce temprano.** Repetir el recorrido auxiliar desde w/2, con las mismas letras. Si llega a y≤3 habiendo utilizado q≤Q impares, su clase módulo 3^(q−1) contiene a lo sumo 2X/3^(q−1) índices hasta X. Se suma por los primeros cruces, a profundidad finita, a lo sumo 2X+1. El primer paso forzado da y=(w−1)/3. Tras dividir por X, el aporte de todos estos w está acotado por

    2 Σ_{w>Y} 1089/(2w+13)² ≤ 545/Y.

**Cruce tardío.** De lo contrario se han usado más de Q impares, pues se cruza antes de terminar o al terminar. Sea s la posición del impar Q. Hasta s el tramo inverso no cruzó partiendo de w/2, por lo que 2A_s≤2ˢw. En la palabra completa A_t>2ᵗw. Si C₀ es el término aditivo de los t−s pasos restantes, se tiene

    A_t = 2^(t−s) A_s + 3^Q C₀,    C₀ ≤ 3^(t−s).

De aquí 2ᵗw<2·3^(Q+t−s), como demuestra `tardio` en Lean. Además C₀≤2^(t−s)(3/2)^(r−Q), por el máximo a peso dado. En consecuencia,

    si t≤T₀,    w < 2 (3/2)^T₀ 3^(Q−s),
    si r≤R,     w < 2 (3/2)^R  2^(Q−s).

Para cada s≥Q hay a lo sumo (s−1 elige Q−1) palabras hasta ese impar. Cada palabra y cada w fijan a lo sumo una clase módulo 3^(Q−1), pues w determina d. Tras dividir por X cada clase aporta a lo sumo 6·3^(−Q). La identidad de la serie geométrica iterada es

    Σ_{s≥Q} (s−1 elige Q−1) b^(Q−s) = (1−1/b)^(−Q),     b>1.

En la primera regla se acota el número de w positivos menores que U por U. En la segunda, por U^α con α=4/3, válido también si U<1. La contribución total tardía queda por debajo de la suma de

    12 (3/2)^T₀ / 2^Q,
    6·2^α (3/2)^(αR) / [3(1−2^(−α))]^Q.

Ambos términos tienden a cero. Basta comprobar (3/2)^(17/10)<2 y (3/2)^(α·137/125)<3(1−2^(−α)). El [control exacto](control_cruce.py) usa 125992/100000 como cota inferior de la raíz cúbica de dos. Finalmente X tiende a infinito y luego Y tiende a infinito. La densidad superior es a lo sumo δ, lo que prueba las igualdades anunciadas.

Para superar esta cobertura con densidad positiva harían falta índices con mejora para los que **cada** testigo satisfaga a la vez t>(17/10) log₃ k y r>(137/125) log₃ k. El argumento no descarta esa posibilidad.

## Comprobaciones

Desde esta carpeta, con `LEAN_PATH` apuntando a un directorio de compilación,

```bash
set -eo pipefail
for f in CruceInverso RestoCruce
do
    lean -R .. -o "$LEAN_PATH/$f.olean" "$f.lean"
done
python3 -B control_cruce.py --pasos 12 --contraste 7 | diff -u evidencia_cruce.txt -
python3 -B control_reserva.py --hasta 300000 --contraste 8192 | diff -u evidencia_reserva_breve.txt -
python3 -B control_reserva.py --hasta 60000000 --contraste 8192 | diff -u evidencia_reserva.txt -
```

Lean 4.32.2 verifica la desigualdad de potencial, la inducción de la masa, la unicidad de clase y la estimación de longitud del cruce tardío. Las consultas de axiomas sólo usan propext, Classical.choice y Quot.sound. La correspondencia con los caminos, las series y los límites son pruebas escritas. El [contraste](evidencia_cruce.txt) invierte las trayectorias en períodos ternarios completos de 2187 índices y comprueba las cotas en 8190 palabras. Para w=12 a escala uno hay 333 cruces contados con multiplicidad y 324 índices distintos. El [control breve](evidencia_reserva_breve.txt) queda en la suite de variaciones. El conteo de 60 millones se conserva por separado.
