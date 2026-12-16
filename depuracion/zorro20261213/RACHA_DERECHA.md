# Ratón, Leonas, Cigarras y Vicuñas · Contactos con la racha inicial del segundo sitio

16 de diciembre de 2026 · [Grafo](GRAFO_ANTERIORES.md) · [Necesidad](RachaDerecha.lean) · [Equivalencia](PlazoDerecha.lean) · [Bandas](FormasDerecha.lean) · [Aislamiento](AislarDerecha.lean) · [Evidencia](evidencia_derecha.txt)

**Si 9 divide al índice positivo k y las primeras i entradas de y son impares, todo contacto con ese sitio desde una consulta anterior exige al menos i+11 pasos del visitante.** El margen once se alcanza. Las [entradas nuevas a desfase fijo](RACHA_INTERIOR.md) dan márgenes de 22 y 28 en los pasos uno y dos, para todo k positivo. Para cualquier i se obtiene además un criterio necesario y suficiente al variar k entre los múltiplos de 3ʳ, r≥2.

## Plazos y sujetos de la comparación

T(n) es n/2 en pares y (3n+1)/2 en impares, en los positivos y continuando tras 1. El peso W_d(b) cuenta entradas impares de b desde la fecha 0 hasta d−1. Sean k=3ʳt, t positivo, x=9k+2 e y=81k+20. La condición de racha es 2ⁱ divisor de y+1, sin exigir que termine en i. Llamamos contacto a la igualdad

    Tʲ(A) = Tⁱ(y),

con A=9l+2 para 0≤l≤k o A=81l+20 para 0≤l<k. Se incluye x para cubrir la reunión directa. En el [grafo](GRAFO_ANTERIORES.md#regla-y-orden-de-las-operaciones) se necesita acotar ambos relojes por H para usar esa coincidencia.

## Criterio exacto

Para i fijo se admiten los parámetros w,m≥0 con q=3ʷ y

    (q,m)=(1,1), (3,2), o bien q≥9 y 1≤2m≤q,
    Tⁱ(q·2ⁱv−m)+1=3ⁱv para todo v positivo.

La última comprobación es finita. Basta ensayar v=1 y v=2, pues al aumentar v en uno, la traslación de 2ⁱq suma siempre lo mismo tras i pasos por la constancia de las primeras i paridades. Poner C=21q−m. Una longitud D es admisible cuando existen tales parámetros y un entero b>0 con

    Tᴰ(b)=C,       W_D(b)=w+r+4.

Para r≥2 hay contacto en los relojes i,j para algún k de la clase si y sólo si existen una longitud admisible D y un n natural que cumplen

    j=i+n+D,       2^(n+D)<3^(n+r+4).

La vuelta se construye siempre desde un extremo derecho anterior. El criterio es finito para i,j dados. Se tiene w+r+4≤D y la cota para b indicada más abajo. Cuando existe un mínimo Dᵢ basta usarlo, pues para j−i fijo todo descenso de D aumenta n. El menor plazo del visitante vale

    Jᵢ(r) = i + ⌊(log₂ 3 / log₂(3/2))·(Dᵢ−r−4)⌋+1.

En efecto 2^D>3^(r+4) como se prueba a continuación, por lo que se necesita n≥1.

## Por qué son necesarios esos restos

Como A<y y Tⁱ(y)+1=(3/2)ⁱ(y+1), se tiene j>i. Poner d=j−i. Invertir los últimos i pasos de la visita con la [forma de entrada](ENTRADA_MENOR.md#forma-de-una-entrada-a-la-racha). Se obtiene

    Tᵈ(A)=q(y+1)−m=C+3^(w+r+4)t.

El lema patron muestra que el par q,m funciona para todo v. En el paso par hacia atrás cambia a 3q,2m y en el impar a q,(2m+1)/3. La integridad de este último restaura las paridades para toda la familia. En particular C≥20 y C+1≤21q.

Sea N=w+r+4, W=W_d(A). Supongamos primero W<N. Retirar la [traslación](MINIMO_ENTRADA.md#necesidad) da

    Tᵈ(b)=C,       W_d(b)=W,      A=b+2ᵈ·3^(N−W)t,      b≥1.

De 3^W(b+1)≤2ᵈ(C+1) se deduce 81k(b+1)≤21(A−b). Por A<81k se tiene b<20. Para el extremo izquierdo A≤9k+2 incluso b<2. Además b≡2 módulo 3, que ya descarta ese extremo. Entre los positivos b<25, toda visita a un valor ≥20 tiene peso ≤5. Si b≡2 módulo 3 el peso es ≤4 y la igualdad exige b=14. Se comprueba en las primeras veinte fechas, pues en la fecha veinte todos están en 1 o 2. El lema pequenos verifica ambas afirmaciones. Como N≥6 se deduce b≡A módulo 9. Esto excluye 14, fuerza W≤3 y da b≡A módulo 27. Para el extremo derecho obligaría a b≡20 módulo 27 con 0<b<20. Queda excluido W<N.

Elegir ahora un sufijo de D pasos con exactamente N impares y escribir d=n+D. Se obtiene Tⁿ(A)=b+2ᴰt, con b que alcanza C en D y peso N. La misma tabla obliga a b≥25. Usando los dos lados de la [desigualdad de altura](MINIMO_ENTRADA.md#necesidad),

    26·3^(r+4) ≤ 21·2ᴰ,
    2^(n+D)t < 2ⁿ(Tⁿ(A)+1) ≤ 3ⁿ(A+1) ≤ 3^(n+r+4)t.

Resultan n≥1 y **52·3^(r+4)≤21·2^(j−i)**. En r=2 el exceso es al menos once. Con k=1494 se alcanza T¹¹(81·1399+20)=81k+20. El supuesto 9∣k importa. Para k=12 y k=33 se tienen T⁴(587)=992 y T⁶(2126)=2693 desde los índices 7 y 26.

## Construcción recíproca

Tomar primero el único resto de t módulo 2ⁱ que hace divisible 3^(r+4)t+21 por 2ⁱ. Resolver después

    27l+7=2ⁿu,        3^(n+1)u=b+1+2ᴰt.

El parámetro u queda en una clase módulo 27·2^(i+D). La [comparación de pendientes](MINIMO_ENTRADA.md#suficiencia-y-corte) da l<k para u bastante grande. El extremo 81l+20 llega tras n pasos a b+2ᴰt y tras D más a C+3^(w+r+4)t. La propiedad de q,m completa los i pasos finales. Los testigos pueden depender de r,i,j.

## Cuánto ayuda avanzar desde y

Los restos (1,1) y (3,2) dan C=20 y C=61. El primero sirve para todo i. El segundo para i≥1, pues una división par deja una racha de i−1 impares. En i=0 sólo cabe el primero. Además m=1 obliga a q=1 al aplicar la fórmula de la racha con v=1. Para todo i vale por tanto

    20·3ʷ ≤ C < 21·3ʷ,       C+1 < 21·3ʷ si w>0.

[El cálculo](minimos_derecha_20261216.txt) toma 2≤r≤100. En todo ese intervalo **Dᵢ=D₁ para cada i≥1**. Para contrastarlo se empieza con testigos de 20 o 61. Si hubiera una mejora a una fecha menor que D, su origen cumpliría

    b ≤ ⌊21·2^(D−1)/3^(r+4)⌋−1.

El máximo de las cotas es 24 090. El control recorre todos esos positivos y descarta una mejora incluso permitiendo la banda completa anterior sin exigir la validez de cada par q,m. Así cubre simultáneamente todo i≥1 en el rango de r tabulado. Los testigos de i=1 dan la cota superior para todo i≥1 mediante la construcción recíproca. Para i=0 sólo se admite C=20.

En 16 de los 99 exponentes se reduce el mínimo j al pasar de i=0 a i=1. La primera mejora es r=14, donde baja de 41 a 37. El ahorro máximo en la tabla es cinco pasos. Para r=31 baja de 63 a 58. La comparación permite variar k. No se deduce una ganancia para cada k ni la estabilidad de Dᵢ fuera del rango.

## Un índice aislado por franja

Para H≥10 y 2H≤h+6 hay en 2ʰ≤k<2^(h+1) un índice para el cual el grafo a H pasos deja la componente de y reducida a su propio prefijo, sin corte y sin conexión con x. Tomar el menor r≥2 con 21·2ᴴ<52·3^(r+4). Si r=2 se tiene 64·3ʳ<2ᴴ. Para r>2 resulta de la minimalidad y 64·63<52·81. Las dos congruencias

    3ʳ ∣ k,       2ᴴ ∣ 81k+21

fijan una clase de período menor que 2^(2H−6). Entra en la franja y se excluye todo contacto con i,j≤H. La racha mantiene cada sitio por encima del corte. La pertenencia al prefijo de y se conserva a lo largo de cualquier arista del grafo, por lo que incluso las cadenas sin límite de consultas anteriores dejan pendiente este índice.

Para h=20 se garantiza así H=13, con testigo 1452411. La obstrucción por franja no llega a 6h/5. El [primer índice pendiente a 24 pasos](PLAZO_TREINTA_CUATRO.md) requiere otra construcción.

## Reproducción

Con [las dependencias hasta MinimoEntrada y GrafoAnteriores](PLAZO_OCHO.md#reproducción) y D el directorio de objetos incluido en LEAN_PATH, ejecutar

    lean --version
    for f in RachaDerecha PlazoDerecha FormasDerecha AislarDerecha
    do
        lean -o "$D/$f.olean" "$f.lean" || exit 1
    done
    python3 -B minimos_derecha.py --maximo 100 --cota 60000 --reloj 180 --salida minimos_derecha_20261216.txt
    python3 -B control_derecha.py --fichero minimos_derecha_20261216.txt --maximo 100 --cota 60000
    python3 -B control_aislados.py --hasta 24 --grandes 50 100

[El generador](minimos_derecha.py) busca los dos destinos entre orígenes impares y construye cada pareja k,l. [El cotejo](control_derecha.py) vuelve a calcular las entradas, prueba las desigualdades en los dos bordes del mínimo y recorre la banda. [La búsqueda inversa](control_aislados.py) visita todos los sitios del prefijo en quince franjas. El guion en las dos mayores indica sólo construcción aritmética. Lean prueba la equivalencia de plazos, la banda necesaria y el aislamiento por franja. El valor de cada mínimo tabulado usa el recuento finito.
