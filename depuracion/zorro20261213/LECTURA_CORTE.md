# Ratón, Leonas, Cigarras y Vicuñas · Cuántas visitas anticipa el valor final

16 de diciembre de 2026 · C127, B118 y A117 · [AnticipoVisitas](AnticipoVisitas.lean) · [LecturaCorte](LecturaCorte.lean) · [Evidencia](evidencia_extremos.txt)

## Medida local de anticipación

En T positivo continuado después de 1, sea a=Tᴴ(x) y S(H,x) la huella acumulada por bajadas. Definir A como el número de índices n≥0 tales que sₙ∈S(H,x) y hay visita efectiva a Zₙ=27n+20 en alguna fecha **estrictamente posterior a H+2**. Se cuentan índices distintos. Las visitas hasta H+2 ya tienen su testigo dos pasos antes dentro del plazo, siempre que se cuente desde la fecha 2.

Si x no desemboca en un ciclo ajeno a 1, vale

    A = |S(a) sin el terminal 1| − indicador(a≡26 mod 36 o a≡80 mod 108).

Las dos clases son disjuntas y expresan que a es una [previa](DICCIONARIO_FUENTE.md). La fórmula usa exclusivamente a. Por el [extremo final](SELECTOR_FINAL.md), cada hoja de S(H,x) alcanza U(a). Si además es accesible desde a, el [criterio del hueco](INTERVALO_VISITAS.md) a plazo cero la sitúa en S(a). Las hojas no triviales de S(a) corresponden a visitas desde H+2. Se descarta la posible visita en H+2. Si esa etiqueta volviera a aparecer, su valor sería periódico y se habría entrado en un ciclo ajeno a 1. [LecturaCorte.siguiente](LecturaCorte.lean) certifica la igualdad para cada n. El recuento se obtiene por la biyección entre índices y terminales mayores que uno.

## Una visita garantizada sin hipótesis cíclica

Si 1 no está en S(H,x), existe una visita a 20 módulo 27 en una fecha ≥H+4 cuya hoja ya pertenece a S(a). De hecho, **la primera visita desde H+4 queda anticipada**. Para probarlo, aplicar [la regla de la primera visita](PRIORIDAD_R.md) desde T²(a). Si T(a) es par, P dos veces o D lleva a T²(a) y todas sus hojas están en S(a). Si T(a) es impar no es previa. Se puede empezar en T(a) cuando a es par y en a cuando a es impar, pues en este último caso ninguno de los dos es previa. La ausencia de visita en cada caso daría la hoja 1.

El desfase de cuatro es alcanzable. Para H=0 y x=11 se tiene S(11)={7} y la trayectoria empieza 11,17,26,13,20. No hay otra visita a esa clase. El [control de los cortes](CONTROL_EXTREMOS.md) incluye las fechas de igualdad en lados reales del laboratorio.
