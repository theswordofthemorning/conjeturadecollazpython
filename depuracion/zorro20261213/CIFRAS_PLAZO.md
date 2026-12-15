# Ratón y Leonas · Las cifras que se necesitan después de la reunión

15 de diciembre de 2026 · [Primer plazo](PRIMER_PLAZO.md) · [Datos](cifras_plazo_20261215.jsonl) · [Evidencia](evidencia_cifras_plazo.txt)

Para cada padre de los 1918 se conoce el primer plazo E en que alguna reunión de igual peso aporta una reducción fuera del corte 19 y los ocho niveles anteriores. El [primer testigo del descuento exacto](primer_plazo_20261215.jsonl) a veces especifica más cifras de las necesarias.

Se conserva el mismo T en positivos, con (3x+1)/2 para el impar y x/2 para el par. Se cuentan pasos tras el corte 16. La cifra del centro es X=T¹⁶(n) y el parámetro de origen t se toma en la cola donde el visitante es menor. Fijar h cifras binarias de X equivale a fijar t módulo 2ʰ. Comparamos tres números.

* E es la primera reunión cuyo resto admite al menos una prolongación nueva.
* H es el mínimo h≥E que garantiza una subclase entera nueva con la reunión a tiempo E.
* R es el primer plazo que garantiza una subclase entera nueva fijando tantas cifras como pasos, aunque se cambie el instante de la reunión.

Se tiene E≤R≤H. Una reunión se conserva al seguir los dos caminos el mismo número de pasos. De los 29 testigos que prolongaban más allá de E, en 21 se puede evitar esa espera. Quedan ocho padres.

| Padres | E | H | R | Distancia elegida |
|---|---:|---:|---:|---:|
| 174831 y 412143 | 12 | 13 | 13 | −133 |
| 176199 | 13 | 15 | 15 | −409 |
| 74175, 270783, 336319, 467391 y 532927 | 13 | 16 | 14 | −243 |

Los otros 1910 padres cumplen E=H=R. Las fechas se refieren al ensayo de [visitantes desplazados](PRIMER_PLAZO.md), con todas las distancias admisibles y el descuento efectivo.

## Una fórmula compartida por cinco padres

Los últimos cinco padres son congruentes con 8639 módulo 65536. Escribir n=8639+65536u, con el índice u≥0 común a todos. Entonces

    m = 8191+62208u,    0<m<n,
    X = 210194+1594323u,    T⁸(m) = X−243.

[Familia8639.lean](Familia8639.lean) comprueba estas relaciones y las dos siguientes en Lean 4.32.2. Para u≡1131 módulo 8192 se tiene X≡2627 módulo 8192 y T²⁹(n)=T²¹(m). Para u≡8706 módulo 16384 se tiene X≡8888 módulo 16384 y T³⁰(n)=T²²(m). En la segunda progresión X ya es par, por lo que ningún nivel tras la racha impar puede intervenir. Cada padre fija u módulo 9, compatible con cualquiera de los dos restos binarios.

En la primera progresión s=v₂(X+1)=2. La salida W=3ˢ(X+1)/2ˢ queda fijada módulo 2048. Entre las 1024 prolongaciones de W módulo 2²¹ hay 32 aciertos del segundo nivel. En cada clase con sólo dos cifras extra todavía queda algún acierto. Con tres más ya se puede elegir X≡43587 módulo 65536, equivalente a u≡25707 módulo 65536, donde quedan fuera todos. Al permitir un paso más de reunión, el segundo resto con X par basta con 14 cifras. La cuenta de solapes es entera y la prueba formal cubre las reuniones.

## Verificación

El [control por columnas de W](control_cifras_plazo.py) busca la primera columna sin aciertos después de escoger las cifras adicionales de X. El [contraste físico](verificar_cifras_plazo.py) recorre todas las distancias que podrían servir un nivel antes de cada mínimo y todos los restos de X en ese nivel, hasta 15 cifras en los casos con demora. Cuando E coincide con la fecha del filtro suficiente ya se tiene H=R=E. Por eso basta conservar los [22 casos restantes](cifras_plazo_20261215.jsonl), con padre, E, plazo del filtro suficiente y dos registros de [cifras, visitante, ejemplo] para H y R.

    python3 -B control_cifras_plazo.py --salida .
    python3 -B verificar_cifras_plazo.py --ruta .
