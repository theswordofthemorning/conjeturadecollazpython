# Ratón y Leonas · Qué distingue a un padre cuando se añade un dígito ternario

18 de diciembre de 2026 · [Precios](PRECIOS.md) · [Permanencia](PERMANENCIA.md) · [Lista de padres](../padres_tres_20261215.txt)

En T, par a la mitad e impar a (3n+1)/2, prolongado tras 1, se escribe n=a+589824t con 0≤a<589824, t≥0 y n>0. El peso w en 16 cuenta impares de entrada. Si X=T¹⁶a, el sitio inicial del ensayo es X+3^(w+2)t. Para a=0 se prolonga el cálculo de X a cero. La clasificación se hace sólo entre padres de **igual peso**. La letra P es par e I impar.

## Recuperar la lista exterior

El [control por términos aditivos](control/clases.py) reproduce los residuos de fase 3 por un cálculo distinto del árbol de Ratón. En la fecha 16 se pregunta por un precio estrictamente mejor que 3ʷ/2¹⁶ en el centro y, en su defecto, por dos precios mejores en los dos sitios laterales de [Tres sitios](../TRES_SITIOS.md). Si el centro y no es múltiplo de tres, para δ=−1,0,1 se ensaya respectivamente

    ⌊y/3⌋, y, 3y+(y mod 3),     precio exigido 3^(w+δ)/2¹⁶.

Basta aquí la búsqueda hasta w+2+δ impares del visitante, determinada por los dígitos comunes al padre en ese sitio. Toda mejora en ese rango tiene longitud ≤19, pues 2^(k−16)<3². Si w≤10, el propio centro mejora. Se obtiene esta partición de los **589824** restos.

| Primer criterio suficiente | Restos |
|---|---:|
| Caída de la pendiente al centro | 527859 |
| Otro origen con mejor pendiente al centro | 55150 |
| Una mejora a cada lado | 15 |
| Ninguno de los tres | 6800 |

Los 6800 coinciden elemento por elemento con la lista. El ensayo de los lados usa que uno de ellos acompaña efectivamente al centro con la relación de pendientes prescrita. La demostración formal de que ningún permanente escapa de la lista usa los certificados anteriores, no este conteo.

## Qué se entiende por igualdad

Para cada D=1,…,13 aplicar la criba directa de [Precios](PRECIOS.md) desde j=16. Se elimina la palabra al primer j donde el precio máximo entre visitantes al centro con ≤D impares supera el actual, contando también al propio sitio. Como w≥11 los primeros D dígitos ternarios son fijos. En todas las fechas posteriores basta leer las paridades sucesivas desde X. Para cada palabra binaria de k letras hay una única clase t módulo 2ᵏ que la sigue. Las clases de **índices** que dan la misma palabra pueden cambiar entre padres.

Dos padres se agrupan si tienen el mismo w y **cada** palabra finita da la misma primera eliminación hasta su última letra, incluida la posibilidad de ninguna. En particular hay igualdad de fracciones supervivientes a cada horizonte. El dato w se conserva expresamente, sin hacer comparaciones entre pesos distintos.

Para comprobarlo basta un árbol finito. Después de u letras I una diferencia entre sitios iniciales divisibles en su diferencia por 3ᵇ pasa a ser divisible por 3^(b+u), por la afinidad de cada paso y la invertibilidad de dos. Al llegar a D−b impares los restos coinciden, y los pesos y relojes también. Si no se llega y el precio sigue ≥1 entonces 2ʲ≤3^(w+D−1), lo que acota j. No hay cola infinita pendiente de contrastar.

El [programa C++](control/igualdades.cpp) calcula el mejor precio por la fecha de la primera inversión impar y da un mismo identificador a los nodos con el mismo par ordenado de hijos. En una comparación a palabra fija, la hoja de D impares aparece simultáneamente en los dos árboles y sólo cuando ninguno fue eliminado antes. Los identificadores distintos proporcionan una palabra que distingue el par. El [segundo programa](control/clases.py) enumera términos e de las palabras hacia delante, usando (3ʳx+e)/2ᵏ. Un visitante con esa palabra existe en y precisamente si 2ᵏy≡e módulo 3ʳ. La condición obliga a las paridades intermedias por reducción módulo dos en orden directo y da un origen positivo por inversión desde un positivo. Para D≤13 toda mejora sobre el precio 1 tiene k≤20. Se comprueba por separado la coincidencia dentro de cada grupo usando los dígitos compartidos, y las [7215 separaciones](evidencia/diferencias.csv) a peso fijo.

| D | Pares distintos (w,X mod 3ᴰ) | Grupos | Padres con el piloto |
|---:|---:|---:|---:|
| 1 | 11 | 9 | 1570 |
| 3 | 53 | 15 | 1570 |
| 6 | 382 | 28 | 1570 |
| 9 | 1141 | 64 | 1570 |
| 10 | 1292 | 80 | 20 |
| 13 | 3953 | 127 | 20 |

Para 212383 el grupo es exactamente w=11 y X≡2 módulo 3 hasta D=9. En D=10,…,13 es w=11 y X≡362 módulo 729. [Todos los niveles](evidencia/esquema.csv) · [Detalle de los grupos](evidencia/grupos.csv) · [Control](evidencia/clases.txt).

## Una misma identidad para veinte subfamilias

La continuación PIPIIPI separa a 212383 de 91 en D=10. En los veinte padres el prefijo de siete letras pasa la criba D=9 pero es eliminado en j=23 por la de D=10. Desde el socio se lee IIIIIIIPIPPIIPP. Para **cada fila** (a,X,t₀,n₀,m₀,c,y₀) de la [tabla](evidencia/veinte.csv) y **todo v≥0** se cumple

    n=a+589824(t₀+128v),    m=m₀+71663616v,     0<m<n,
    256m=243n+c,            T²³n=T¹⁵m=y₀+3¹⁷v.

En el piloto t₀=63, m₀=35473535 y c=275. El núcleo de [Lean](lean/Veinte.lean) comprueba las veinte bases, la distinción de los padres, ambos pesos y la identidad en v, con los [axiomas indicados](evidencia/axiomas_veinte.txt). La comparación de cribas pertenece al cálculo finito independiente. Se puede repetir con `bash comprobar.sh clases` y la prueba con `bash comprobar.sh local`.

Cada progresión ocupa 1/128 de su padre. En el piloto ya estaba íntegramente cubierta por el perfil de fecha 30. El cambio de D explica qué visitante se puede trasladar y cuándo se distingue el padre de otros que parecían idénticos. Sigue faltando una regla que cubra todos los parámetros del piloto.
