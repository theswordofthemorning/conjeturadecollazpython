# Adelanto mínimo en cada una de las 16 fechas comunes

18 de diciembre de 2026 · [Primera fecha](FECHA_IMPAR.md) · [Diez padres](../DIEZ_PADRES.md) · [Resumen de la tabla](evidencia/adelanto_impar.txt)

## C · Los dos relojes

En los positivos, T divide por dos al par y lleva el impar x a (3x+1)/2, incluso después de llegar a 1. Escribir w(h,n) para el número de entradas impares entre n y T^(h−1)n, ambas inclusive. Dado a de los [6800](../QUINCE_MENOS.md), sea n=a+589824t, t entero no negativo. A cada h=1,…,16 le corresponde el mínimo

    Δ(a,h) = min { w(j,m)−w(h,n) : t≥0, 0<m<n, j≥0, T^j m=T^h n }.

Hay dos operaciones distintas. Primero se permite variar t para hallar el mínimo del padre a en ese sitio. Luego se determinan **todos los t** que lo alcanzan. No hay límite previo sobre j. En [la otra pregunta](FECHA_IMPAR.md) se fijaba el cupo en función de la fecha del mapa impar S y se buscaba la primera fecha. Aquí se fija el sitio en el mapa T y se optimiza el cupo.

Para r=v₂(a+1), el resultado en los 108800 pares (a,h) es el siguiente. La última columna contiene un aditivo de un testigo, explicado abajo.

| a mod 9 | condición | Δ | c | b |
|---:|:---|---:|---:|---:|
| 1 | todas | 4 | 2 | −7 |
| 3 | todas | 6 | 3 | 3 |
| 7 | todas | 6 | 3 | 1 |
| 0 | h≤r+1 | 7 | 4 | 9 |
| 0 | h>r+1 salvo las excepciones | 6 | 3 | 9 |
| 6 | h≤r+1 | 9 | 5 | 33 |
| 6 | h>r+1 | 4 | 2 | 3 |
| 0 | a=51327 con h≥15 o a=125055 con h=16 | 4 | 2 | −9 |

En cada caso el soporte en t es una o dos progresiones de módulo p=3^(Δ−2). Los [9594 tramos](evidencia/tramos_impar.csv) dan los extremos inclusivos, c, Δ, p, dos restos y los dos primeros visitantes asociados. Si se repite el resto hay una sola progresión. Hay [dos restos distintos](evidencia/empates_impar.csv) en 181 pares (a,h) de 76 padres. Una fila de empates puede abarcar varias fechas. El reparto de los padres al paso 16 es 2720, 4076, 2 y 2 para Δ=4,6,7 y 9, respectivamente.

## B · Cómo encontrar las progresiones

Sea y=T^h n y w=w(h,n). Los primeros h bits de n y sus dos primeros trits fijan y módulo 3^(w+2), pues

    y=T^h a + 2^(16−h)·3^(w+2)·t.

Una inversa que consume una entrada impar puede realizarse en g≥1 pasos cuando 2^g y≡1 mod 3 y da (2^g y−1)/3. Para consumir exactamente u entradas impares con el menor número s de pasos se termina en un impar, sin duplicar después de la última inversa impar. Por tanto

    s₀(y)=0,
    sᵤ(y)=min_g [ g + s_(u−1)((2^g y−1)/3) ].

Si u>0 y 3|y, se toma infinito. En las unidades basta buscar hasta 4u, porque entre los dos primeros g admisibles uno deja una unidad. En efecto, las dos preimágenes son z y 4z+1. Por inducción sᵤ sólo depende de y módulo 3^u. Se aplica con u=w+2. El [cálculo entero](control/adelanto_impar.py) obtiene

    c=s_(w+2)(y)−h−2,        U=(2^(c+2)n+b)/9,        T^(h+c+2)U=y.

La fórmula para U se debe a que la inversa tiene pendiente 2^s/3^u. Se guardan todos los aditivos b de las inversas de longitud mínima. Al avanzar h una unidad se puede prolongar el camino de U una unidad, así que c no aumenta y, mientras se mantenga, no se pierden aditivos.

Para mejorar estrictamente la pendiente mediante q inversas impares adicionales, cada una de coste un paso, se pide 2^(c+2+q)<3^(2+q). El primer q que lo consigue para c=2,3,4,5 es respectivamente 2,4,5,7. Con Δ=q+2 se resuelve la congruencia

    U+1≡0 mod 3^q,      m=2^q·((U+1)/3^q)−1,      T^(h+c+Δ)m=y.

Hay una única solución t mod 3^q por b, ya que el coeficiente de t en U es 2^(c+18). La búsqueda por pendientes proporciona candidatos. Queda por comprobar el orden físico 0<m<n para toda la progresión, que no haya otras progresiones óptimas y que ningún visitante menor tenga menos entradas impares.

Las dos excepciones admiten una explicación directa. Para a=51327 a partir de h=15 y a=125055 a partir de h=16 coinciden T^(h+2)(4n−1) y T^h n con el mismo número de impares. Basta calcular en a hasta los dos cortes iniciales y trasladar por el incremento 2^(h+2)·9·2^(16−h) de 4n−1. Además T²(16n/9−1)=4n−1 con dos entradas impares. Se obtiene c=2 en lugar de 3 y Δ pasa de 6 a 4.

## A · Comprobación independiente del mínimo y del soporte

[AdelantoImpar](lean/AdelantoImpar.lean) parte de un sitio Y+Bv, un origen N+Av y un presupuesto k de entradas impares. La coordenada del parámetro original es t+C v. El límite

    2^k(T^j m+1) ≤ 3^k(m+1)    cuando w(j,m)≤k

permite descartar un nodo si 2^k(Y+1)>3^k N y 2^k B≥3^k A. Si k=0 sólo quedan mitades. Se exige que el sitio sea ya ≥ al origen en toda la rama o que cada parámetro sea de un resto admitido. Con k>0 se exige lo primero y se estudian las dos últimas operaciones posibles, duplicar el sitio o invertir una entrada impar. Si 3 no divide a B se separa v en tres restos antes de la segunda alternativa. Agotar el límite de recursión sin justificar un nodo hace fallar la prueba.

En cada [tramo](lean/IntervaloImpar.lean) se comprueba ese límite inferior en el **último** h con k=w+Δ, y las identidades en el **primero**. Para trasladar una identidad de t=r a t=r+p v se incrementa m en 2^(16+c+Δ)v. Esto conserva todas las paridades necesarias, la igualdad y el orden. Cualquier encuentro puede prolongarse por un camino común, sin variar la diferencia de pesos. Las exclusiones retroceden y los testigos avanzan en todo el tramo.

[BandasImpares](lean/BandasImpares.lean) comprueba que los tramos cubran las 16 fechas, que Δ sea el indicado y el módulo el prescrito. El comando `bash comprobar.sh adelanto` reconstruye las tablas y 68 bloques de 100 padres. El teorema generado CortesImpares.universal toma a de QuinceMenos.pendientes y cualquier h del intervalo. Proporciona existencia de un t, cota inferior para todo m<n y equivalencia exacta para cada t entre alcanzar la cota y pertenecer a los restos certificados. [Lista de axiomas](evidencia/axiomas_adelanto_impar.txt). La optimización de s, el recuento de empates y su distribución son cálculos independientes de esta prueba.

En 212383 se obtiene Δ=4 **en las 16 fechas**, con t≡4 mod 9. Para t=4+9v funciona m=2031943+2²²v. Fuera de ese resto se necesitan más de cuatro entradas impares adicionales para reunirse en cualquiera de esos sitios. Esto deja abierta la entrada con más impares o en un sitio posterior. Los 6800 siguen pendientes.
