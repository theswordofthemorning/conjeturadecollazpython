# Ratón, Leonas, Cigarras y Vicuñas · El primer índice que conserva ambos lados

17 de diciembre de 2026 · C240, B231 y A230 · [Racha](VISITA_SIETE.md) · [Vecinos](VECINAS_LAZO.md) · [Lean](RelevoSiete.lean) · [Evidencia](evidencia_relevo_siete.txt)

Para T en positivos, dividir por dos el par y llevar el impar a (3x+1)/2. Continuar después de 1. Escribir a∼b si sus trayectorias tienen un sitio común, con tiempos independientes. Para t natural desde cero sean qₜ=24t+19, uₜ=9t+7, yₜ=81t+64. Sea P(t) la afirmación uₜ∼yₜ.

**Si t=18v, el índice F(t)=64v+2 conserva por separado ambas clases de encuentro.** En la familia de la [obstrucción de plazo](VISITA_SIETE.md#a229-muchos-índices-sin-contacto), F(t) es el menor índice distinto que permite entrar por la izquierda. El mismo índice sirve a la derecha. Esto permite cambiar de representante. La reunión de los dos lados distintos sigue abierta.

## C240 · Dos encuentros

Poner f=F(t). Se tienen las identidades

    T⁶(u_f)=T(uₜ)=243v+11,     T⁵(y_f)=yₜ=1458v+64.

La tabla da los dos caminos desde f. Sus pesos, números de entradas impares anteriores al destino, son 3 y 2 respectivamente.

| Paso | Desde u_f | Desde y_f |
|---:|---:|---:|
| 0 | 576v+25 | 5184v+226 |
| 1 | 864v+38 | 2592v+113 |
| 2 | 432v+19 | 3888v+170 |
| 3 | 648v+29 | 1944v+85 |
| 4 | 972v+44 | 2916v+128 |
| 5 | 486v+22 | 1458v+64 |
| 6 | 243v+11 | |

Por transitividad P(t) equivale a P(f). Para cada clase fija de encuentro, la separación de sus colores también se conserva en ambos sentidos. La tabla se obtuvo buscando un camino de [Ratón](UNA_CLASE.md#por-qué-basta-una-clase) entre qₜ y 2qₜ. La palabra 1204330721 sólo consulta q_f. Las identidades directas certifican lo que sucede en las órbitas sin necesitar la búsqueda.

Por ejemplo t=162, f=578. Los dos extremos izquierdos, 1465 y 5209, llegan a 2198 en uno y seis pasos. Los derechos, 13186 y 46882, llegan a 13186 en cero y cinco. En este ejemplo se puede comprobar además la reunión entre lados distintos. El primer par llega a 20 en 19 y 76 pasos. El segundo llega allí en 24 y 81. Desde 20 restan seis pasos hasta 1. Para usar la segunda consulta en general hay que justificarla sin asumir la primera.

## B231 · Todos los contactos hasta f

Supóngase 18∣t, 3^(r+4)∣t, 2ⁱ∣uₜ+1, con r,i naturales. Si A es uₖ o yₖ para algún 0≤k≤f, Tʲ(A)=Tⁱ(uₜ) y wⱼ(A)≤i+r+2, la lista completa de posibilidades es

| A | j | wⱼ(A) | Condición |
|---|---:|---:|---|
| uₜ | i | i | siempre |
| u_f | i+5 | i+2 | i≥1 |

La segunda fila se obtiene prolongando C240. Para probar que no hay más, observar que u_f=32t+25 e y_f=288t+226. Usar la [forma de entrada](VISITA_SIETE.md#c239-mínimo-exacto-durante-la-racha) con esta precisión adicional.

| Q | M posibles según la recurrencia |
|---:|---|
| 1 | 1 |
| 3 | 2 |
| 9 | 3, 4 |
| 27 | 6, 8 |
| 81 | 11, 12, 16 |
| 243 o ≥729 | basta 1≤M≤Q/2 |

Se comprueba inductivamente con las transiciones (3Q,2M) y (Q,(2M+1)/3) cuando son enteras. La tabla sólo necesita ser una cota por inclusión.

**Si j<i**, se tiene A+M=QL con 3∣L y L≥3(uₜ+1)/2. Q=1 daría A≡2 mod 3. Para Q≥3 ya se tiene A>u_f. Si Q es 3 o 9, el resto −M mod 9 excluye yₖ≡1 mod 9. Para Q≥27 se tiene A≥27(L−1)>y_f.

**Si j=d+i**, usar la traslación de B230. Se obtiene un B positivo con

    A=B+2ᵈn,   81∣n,   3ʷn=9Qt,   w=w_d(B),
    Tᵈ(B)=8Q−M,    8·2ᵈn≥9t(B+1).

Si A=uₖ entonces B≡7 mod 9. Desde B≥34, la última desigualdad daría A>u_f. Quedan 7, 16 y 25. Si A=yₖ entonces B≡64 mod 81. Desde B≥307 se tendría A>y_f. Quedan 64, 145 y 226.

Los valores de 8Q−M pertenecen a {7,22,68,69,208,210,632,636,637}, al intervalo [1823,1943] o a [5468,∞). El siguiente control finito es exhaustivo porque tras llegar a 1 sólo aparecen 1 y 2.

| B | Primera fecha en 1 | Fechas en el conjunto permitido | Sitio |
|---:|---:|---|---|
| 7 | 11 | 0 | 7 |
| 16 | 4 | ninguna | |
| 25 | 16 | 5 | 22 |
| 64 | 6 | ninguna | |
| 145 | 74 | ninguna | |
| 226 | 11 | ninguna | |

El 7 da Q=1, d=0 y A=uₜ. El 25 da Q=3, d=5, w=3, n=t y A=u_f. Aquí i≥1 porque el exponente de Q cuenta los pasos pares entre los últimos i. Esta clasificación no usa una hipótesis global sobre T.

En los mismos ≥2^(0,912h) índices de la construcción de A229, para h suficientemente grande, el **menor índice distinto con contacto en todo el prefijo hasta H**, con presupuesto fijo r+2, es f. La racha tiene al menos un paso y r≥1. Para las fechas posteriores basta el mismo margen de altura de A229 pues y_f+1≤32(uₜ+1). En la fecha 1 se necesitan exactamente tres impares desde u_f. Se ha identificado un índice vecino en el grafo de consultas, aunque su valor numérico es mayor.

## A230 · Elegir representantes sin perder el exponente

Las flechas t → F(t) forman cadenas finitas sin ramificaciones. Para t impar no hay salida. Para t par escribir b=(23t+18)/2. Hay salida si y sólo si 9∣b, y b pasa a 32b/9. Por tanto se pueden dar exactamente ⌊ν₃(b)/2⌋ pasos hacia delante. Hay entrada si y sólo si t≡2 mod 64 y la inversa es 18(t−2)/64. El índice decrece estrictamente al retroceder. Se puede exigir P sólo en los extremos finales (18∤t) o sólo en los iniciales (t≢2 mod 64). Cada una de las dos exigencias equivale a Collatz por la [reducción a vecinos](VECINAS_LAZO.md). La longitud hacia delante no tiene cota uniforme.

Para conservar la escala en un solo paso, **basta trabajar con 36∤t**. Si 36∣t, entonces f≡2 mod 4 y qₜ<q_f<4qₜ. Enviar estos índices a f y dejar fijos todos los demás tiene multiplicidad a lo sumo dos por inyectividad de F. Toda la familia construida en A229 tiene 36∣t para h grande, por la racha y la congruencia ternaria.

Para una clase fija de encuentro, sea Bₙ el número de separaciones permanentes que produce en el bloque 32ⁿ≤qₜ<32ⁿ⁺¹, y Dₙ la misma cuenta con 36∤t. Se obtiene

    Bₙ ≤ 2Dₙ + Dₙ₊₁.

En el bloque siguiente sólo pueden contarse imágenes de índices omitidos. Así, si Uₙ cuenta pendientes válidos sólo en los representantes con 36∤t y satisface la [regla de 23](COLA_LAZOS.md#objetivo-por-bloques-de-razón-32), se tendría Bₙ=O(23ⁿ) para toda clase fija. Esto contradice la cota inferior para una clase excepcional del nivel 20. Queda por demostrar la recurrencia. Un certificado en f que use P(t) como hipótesis no resuelve P(t) al volver por esta flecha. La búsqueda debe justificar el encuentro fuera de la cadena o contar la frontera sin asumirlo.

## El contacto al cambiar de representante

La eliminación de 36∣t permite una comprobación adicional. También en la fila reducida quedan demasiados pendientes si sólo se admite la reunión directa o el contacto con un representante anterior mediante visitantes cortos.

Para h'=5(n+1), H'=⌊122h'/125⌋ y r'=⌊3h'/200⌋, en el bloque de índice n+1 hay al menos 2^(0,912(h'−5)) representantes f con 36∤f que cumplen simultáneamente

- Tⁱ(u_f)≠Tʲ(y_f) para i,j≤H'.
- Ningún Tⁱ(u_f), i≤H', es alcanzado desde los extremos de **ningún** k<f con 36∤k y wⱼ≤r'+2. Si se admiten todos los k<f, el único índice con contacto es el t que se acaba de omitir.

En efecto, en la construcción de A229 con h=h'−5 usar H=H'+1 y r=r'+6. Sólo se modifican constantes aditivas en ambos plazos. Se conservan la holgura exponencial de los representantes, la desviación admisible, el margen de altura y el exponente estricto. Las condiciones 18∣t y 36∣t se cumplen para h grande. Además 3∣t/18, por lo que f≡2 mod 3 ya es final. Como 9q_f=32qₜ−5 y qₜ∈[16·2ʰ,32·2ʰ), se tiene 32·2ʰ≤q_f<128·2ʰ, dentro del bloque siguiente. Los f son distintos.

En una reunión directa desde f, avanzar los dos relojes en Δ=max(0,6−i,5−j). Por C240 se obtendría una reunión desde t con tiempos i+Δ−5 y j+Δ−5, ambos entre 0 y H. En una visita desde el índice k a la izquierda de f, usar Δ=max(0,6−i). Se alcanza la izquierda de t en i+Δ−5, entre 1 y H, consumiendo a lo sumo seis impares más en el visitante. Por B231 y el margen posterior de altura, el único índice menor que f que puede hacerlo es t. Éste sí da contacto por C240. No se ha excluido usar otro tipo de conexión, por ejemplo conocer por otro medio la clase de un entero entre uₜ y u_f.

## Control

[RelevoSiete.lean](RelevoSiete.lean) certifica las dos identidades con sus pesos, la lista de Q,M, el filtro de destinos y los tramos finitos de 16, 64, 145, 226 y 11. Desde 7 se pasa a 11 y desde 25 a 22 y luego a 11. [VisitaSiete.lean](VisitaSiete.lean) y [AnterioresSiete.lean](AnterioresSiete.lean) cubren los lemas locales previos. El teorema `contactos` formaliza la necesidad completa de B231, `prolongar` da la segunda entrada y `escala` comprueba las identidades de dilatación. Los teoremas `representantes`, `iniciales` y `finales` prueban las tres equivalencias con la llegada universal a 1. `bloques` compara las longitudes de listas para una clase fija. Exige que la lista de partida no tenga duplicados y que las dos listas receptoras cubran todos los representantes de la frontera en su bloque. `trasladarPar`, `trasladarVisita` y `unicoAnterior` verifican el ajuste de los relojes y la unicidad condicionada al control del prefijo original.

La extensión por altura, la cuenta asintótica, la fórmula para la longitud exacta de la cadena y la aplicación del criterio de la cola son pruebas escritas. [Registro de axiomas](evidencia_lean_siete.txt).

El [control de enteros](control_relevo_siete.py) genera los M por cierre de las dos operaciones y recorre además el árbol inverso real por cada sitio ensayado. Incluye t=0, i=0 y el límite del presupuesto. [Resultados finitos](evidencia_relevo_siete.txt). Desde esta carpeta con D temporal vacío y Lean 4.32.2,

    python3 -B control_relevo_siete.py --maximo 100000 --radio 512 --cifras 5 --longitud 10
    python3 -B preparar_relevo.py --salida "$D/lean" RelevoSiete
    (cd "$D/lean" && export LEAN_PATH=. && while read -r n; do lean -o "$n.olean" "$n.lean" || exit 1; done < orden.txt)
