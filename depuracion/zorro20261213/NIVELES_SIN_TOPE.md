# Ratón y Leonas · Todos los niveles de la derecha en una misma cota

15 de diciembre de 2026 · [Rachas](RACHAS_SIN_TOPE.md) · [Aplicación a las salidas](SALIDAS_LARGAS.md) · [Evidencia](evidencia_salidas_largas.txt)

**Para cada uno de los 6800 padres y cada s≥2, la unión de los niveles 0 a K recibe visitas de menores en a lo sumo el 49,4787516527 % de la rama, para todo K finito.** El visitante dispone de tiempo ilimitado. La cota vale también al afinar la rama con cualquier clase binaria fija. Es una cota de densidad natural relativa. No se intercambia la unión infinita con el límite de densidad.

Usar T(n)=n/2 para pares y (3n+1)/2 para impares en enteros positivos, continuando tras el 1. Escribir n=a+Mt, M=9·2¹⁶, X=T¹⁶(n)=x+3ᵖt, 13≤p≤18, t≥0. Se exige 2ˢ∣X+1, es decir, al menos s entradas impares desde el corte 16. Fijar q=(X+1)/2ˢ. Los sitios y el criterio de visita son

    Y(k)=3^(s+k)q−1,    0≤k≤K,
    Tʲ(m)=Y(k),    j≥0,    0<m<n.

El centro en 16+s es Y(0). Un nivel k distinto de cero es un objetivo auxiliar. No se supone que el centro vaya a pasar por él. Los niveles negativos que sí conectan con un menor son indispensables para superar el techo en la aplicación a salidas largas.

## Contar una sola vez cada punto de partida

Los niveles 0 y 1 ya se acotaron en [rachas sin tope](RACHAS_SIN_TOPE.md). Se conserva el total por padre. Fijar k≥2 y deshacer la visita. Una palabra con v impares y r pares tiene pendiente relativa al origen

    (3ᵖ/M)·2^(r+k)·(3/2)^(s+k−v).

Si v≤s+k ésta supera uno. En cualquier palabra fija sólo quedan excepciones finitas al exigir un visitante menor. Trabajar primero con un límite común al reloj j. Para quitarlo, [imagen pequeña](../revision20261209/VISITAS_SIN_TOPE.md) controla la cola porque cada objetivo es inyectivo y de tamaño O(n) a s y k fijos. Esto justifica también la restricción a una subclase binaria de densidad positiva. En ella los residuos ternarios de t siguen siendo uniformes.

Detener la inversión exactamente al retirar s+k impares. Como en la [cuenta desde −1](RACHAS_SIN_TOPE.md#2-los-desvíos-se-cuentan-con-1), el sitio es

    U=2ʰ(X+1)−z,    h=r+k.

Se incluye expresamente el camino directo z=1, r=0. En otro caso −z llega por primera vez a −1 tras i impares y r pares, con i≤s+k, z impar y z≤2ʳ. La cuenta permite todos los i. Para un par (h,z) se prolonga U una sola vez. El número r está fijado por z y por tanto también k. La cuenta usa la pendiente 2ʰ3ᵖ en t, independientemente de cuántos impares iniciales se deshicieron sin desvío.

## Presupuesto y control

Para h<12 hay 60 pares, incluidas diez ramas directas. Se invierten los p impares restantes y al llegar a la pendiente 2ᴶ en t se aplica el [potencial de primeros cruces](TRES_SITIOS.md#techo-aun-sin-límite-de-reloj-del-visitante). El contador J empieza en h. Se suman los primeros cruces hasta 240 pasos adicionales y el potencial sobrante. Si quedan f factores de tres y J+f alcanza o supera 28, basta el presupuesto M²·4^(−J)·(4/15)ᶠ. La primera implementación reserva masa uno si la pendiente cruza o iguala la del origen antes de ese cálculo. No ocurrió en ningún caso. El coste del resto con h≥12 es a lo sumo M²(4/15)ᵖ veces

    Σ_{(z,i,r), r<24} (4/3)·4^(−max(12,r+2)) + 2^(−24)/12
      = 600971173 / 211106232532992.

Se incluye (1,0,0). Para r≥24 se usó la cota de 2^(r−1) impares por r y la suma de 4^(−k) para k≥2, igual a 1/12. Así se permite cualquier K finito. El mayor total redondeado hacia arriba en billonésimas se da en el padre 566175.

[El cálculo](niveles_sin_tope.py) invierte paso a paso. [El contraste](contraste_niveles.py) usa bloques, las primeras llegadas calculadas hacia delante, la cuenta binomial de los primeros cruces y la resta del peso corto al total. Coincidieron todos los subtotales por padre. Para repetirlo con los archivos temporales de [A21](RACHAS_SIN_TOPE.md#pruebas-y-controles), ejecutar

    python3 -B niveles_sin_tope.py --ruta . --anterior "$directorio/rachas.txt" --salida "$directorio/niveles.txt"
    python3 -B contraste_niveles.py --lab "$directorio"

Esta parte es una prueba escrita con cálculo externo. [RachasSinTope.lean](RachasSinTope.lean) comprueba la identificación de los contadores y el traslado desde el negativo. La suma de densidades y los 6800 presupuestos quedan fuera del núcleo.
