# Vicuñas. Cuándo el conteo por clases alcanza a cada entero

En el [censo ampliado de los alumnos](ENCUENTROS_CON_MENORES.md), para **todos** los m≥2, todos los t≤330 y cada b=1,…,7, la regla por clases coincide exactamente con la prueba física de descenso y encuentro desde cualquier entero menor con hasta b impares. Para b=1 se comprobó hasta t=1000. Por tanto las cifras de la tabla a t=32 se aplican desde el primer representante de cada clase. Estas afirmaciones sobre encuentros se refieren al inventario ampliado con ese b. En la población de múltiplos de tres no existen las dos raíces de los encuentros triangulares originales.

**Reducción a un borde pequeño.** Mientras no se haya cruzado antes la barrera del descenso en la parte multiplicativa, se tiene yⱼ=P(m+A) con P=3ˢ/2ʲ y 0≤A≤j/3, al sumar 1/(3Pᵢ) en los prefijos impares anteriores. Una palabra testigo lleva a al valor Qa+β, con Q=3ʰ/2ᵏ y 0≤β≤C=(3/2)ᵇ−1. Omitir los pares y aplicar todos los impares desde cero da esa cota para β. En una palabra compatible comparamos yⱼ con Qm+β para decidir si a<m.

- Para P<Q, el signo físico de la comparación ya es el de las pendientes cuando m>jP/[3(Q−P)].
- Para P>Q, basta m>C/(P−Q).
- Para P=Q decide exactamente la comparación de los términos aditivos. Para el descenso se aplican Q=1 y β=0 con la comparación estricta correspondiente.

Al tratar el encuentro se pueden dejar de lado los prefijos que ya descendieron. Por ello los Q<1 sólo requieren m>C/(1−Q), una vez que P≥1. Para cada h≤b el mayor Q por debajo de uno utiliza el primer k con 2ᵏ>3ʰ. Los Q≥1 posibles son finitos. Para cada j,Q sólo hay que tomar la potencia de tres inmediatamente inferior y la inmediatamente superior a Q·2ʲ para obtener los dos mayores umbrales. La cota inferior en P<Q se usa también en el primer cruce del descenso, donde todos los productos anteriores siguen ≥1. Esto prueba la coincidencia por encima del umbral por inducción hasta el primer desacuerdo entre las dos reglas.

Para t=330 los siete cortes enteros van de 20 338 a 20 978. Para b=1,t=1000 el corte es 158 395. Por debajo se recorren todos los enteros en orden, guardando todos los puntos alcanzados por semillas estrictamente menores con hasta b impares, incluidas cuantas divisiones pares quepan. Una repetición ya no introduce puntos nuevos. El cotejo no halló discrepancia en ningún plazo, ni siquiera fuera de los múltiplos de tres. El resultado del descenso solo también se cotejó en cada entero. La extensión a plazos arbitrarios queda abierta.

[Verificador y fórmula del corte](bordes_encuentros_menores.py) · [Resultados](evidencia_bordes_encuentros.txt).
