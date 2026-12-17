# Ratón, Leonas, Cigarras y Vicuñas · Intersección de dos prefijos por visitas ordinarias

16 de diciembre de 2026 · C133, B124 y A123 · [ReconstruccionHojas](ReconstruccionHojas.lean) · [Evidencia](evidencia_ventana_exacta.txt)

Para dos positivos x,y y plazos enteros H,J≥0, usar en cada caso su [fecha final](PREFIJO_EXACTO.md). Para x definimos

    U(x,H)  ⇔  Tᴰx pertenece a {1,5}
    N(x,H)  =  { n ≥ 0 | Tʲx = 27n+20 para algún j entre 2 y D+2 }

con D=H+λ(Tᴴx). Se siguen dando pasos de T después de alcanzar uno. Son datos de dos prefijos ordinarios finitos.

**Criterio de contacto.** Las huellas por bajadas tienen al menos una hoja común si y sólo si se cumplen ambos U o se cortan los conjuntos N. Los intervalos se calculan por separado. No se exige coincidencia de fechas.

En efecto, la hoja 1 queda decidida por U, pues ni 1 ni 5 son previas. Para las otras hojas el [diccionario](DICCIONARIO_FUENTE.md) da existencia y unicidad del terminal de cada fuente y de la fuente de cada terminal. Por tanto la igualdad de terminales equivale a la de etiquetas n. Si U falla, el último valor leído en D+2 es Zₙ para la fuente del selector final. Si U vale todavía hay que leer N, como en x=17, H=0, con hojas 7 y 1.

## Del contacto a la red

Para cada etiqueta guardar un primer lado y unirle cada lado posterior que la lee. Por etiqueta se obtiene una estrella que conecta todos sus lados. Al tomar cierre transitivo se recupera la misma partición de lados que al unir por hojas. La prueba en Lean cubre el criterio por pareja. La consecuencia para la partición es una deducción escrita y se [comprueba](CONTROL_VENTANA.md) por código de lado.

No hace falta ordenar las etiquetas por alcanzabilidad. En particular el [intervalo por orden](INTERVALO_VISITAS.md) y este intervalo por fechas tienen hipótesis distintas. Un ciclo exterior hipotético no altera el criterio de contacto.
