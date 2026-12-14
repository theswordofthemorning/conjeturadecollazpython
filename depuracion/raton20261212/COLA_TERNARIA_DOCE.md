# Cuánto pueden añadir las visitas con desfase d≤1

[Familia, relojes y corte (C)](MARGEN_VARIABLE.md) · [Cálculo racional](cola_ternaria_doce.py) · [Evidencia](evidencia_cola_ternaria_doce.txt)

**Resultado.** Para cada a≥10R+4B+6, B≥0 y R≥1, en cada resto impar de Q módulo 2ᴿ, al menos el 44,1874254 % en densidad relativa queda libre de las visitas de tipo (C). Éstas incluyen todas las visitas hasta la cima inclusive y las posteriores con d≤1. Como las demás exigen el criterio binario E, la fracción F sin visita en todo el rectángulo satisface

    F ≥ 0,441874254 (1−θ(B,R)).

La prueba usa la medida uniforme sobre las cifras ternarias de u. A plazos fijos sólo hay un número finito de palabras que puedan certificar una visita. Toda condición sobre un número finito de cifras ternarias se distribuye igual al fijar el resto binario, por el teorema chino del resto. Las mayoraciones infinitas siguientes se usan para acotar todas esas uniones finitas a la vez.

## Separar las cifras libres

El [corte finito](MARGEN_VARIABLE.md#qué-elimina-el-corte-finito) deja sólo

    T^ℓ(m)=2ᵏ3ᵛY−b,   k≥−1,   v≥0,   s=S_ℓ(m)>n=12+v,   Y=Z+3¹²u.

Para una palabra fijada, m es afín en u con pendiente 2^(ℓ+k) 3^(n−s). La pendiente de x es 2¹⁸. Son distintas porque s>n. Para que m<x en una clase no acotada se necesita

    3^(s−n) / 2^(ℓ+k−18) > 1.

Descartar los casos de pendiente mayor sólo pierde un conjunto finito a plazos fijos. Leemos la palabra en sentido inverso desde el sitio del corte. Hasta la enésima inversión impar, incluida, su legalidad es independiente de u. Cada duplicación preserva los factores de tres de la diferencia y cada paso impar consume uno. Cuando k=−1, trabajar módulo potencias de tres con el inverso de 2 da las mismas congruencias que con Y par en los casos físicos.

Si en ese punto han transcurrido t pasos, el valor alcanzado tiene pendiente 2^(t+k) en u, una unidad módulo tres. Fijar u módulo nueve deja conocidas exactamente las dos primeras cifras ternarias de ese valor. En las siguientes se usa la ley uniforme. Por cada continuación de longitud l con p impares la ganancia relativa pasa de G=2^(18−k−t) a G·3ᵖ/2ˡ. Para una visita hace falta que en algún momento supere uno. Se permite éxito inmediato si G>1 aunque falte una inversión impar.

## Cota para continuar

Con q cifras conocidas una cota superior es min(1,3^q G²). En efecto, la [suma de primeros cruces](../revision20261209/ANTEPASADOS_POR_FACTOR.md) atribuye a la palabra de longitud l con p impares el peso 3ᵖ/4ˡ. Los pesos de los primeros cruces suman a lo sumo uno porque son prefijos incompatibles bajo la ley auxiliar de probabilidades 1/4 y 3/4. Su probabilidad de ser legal desde un valor uniforme es 3^(−p), ya que las inversiones imponen una clase módulo 3ᵖ. En el cruce 3^(−p)≤G²·3ᵖ/4ˡ. Condicionar q cifras multiplica el techo por 3^q a lo sumo.

La rutina `extra` toma el mínimo de ese techo y la suma de dos cotas recursivas durante 36 pasos adicionales. Si G>1 devuelve uno. Si G≤1 y se conoce una cifra cero módulo tres, sólo caben duplicaciones y devuelve cero. En el resto de los casos opera así sobre un valor y.

- Duplicar y conserva q y cambia G por G/2.
- Con q>0 se admite la inversión impar sólo si y≡2 módulo tres. Quedan q−1 cifras, el sitio es (2y−1)/3 y la ganancia 3G/2.
- Con q=0 las duplicaciones conservan la ley uniforme. La inversión impar cuesta un factor 1/3 y deja otra vez la ley uniforme.

Se suman probabilidades como cota de unión. Los sucesos en las dos ramas pueden solaparse.

## Control de todos los cortes

Las magnitudes b comienzan en 1. Para pasar del nivel v al v+1 se duplica cada magnitud y se permiten cero o más aplicaciones enteras de w↦(2w+1)/3, que desde w>1 decrecen estrictamente. Esto cubre toda inversión de −1 con v duplicaciones, sin contar por separado repeticiones iniciales en −1. Sea Nᵥ el número de magnitudes a ese nivel. Se cumple Nᵥ≤2ᵛ.

Hasta agotar las n inversiones impares, el siguiente bloque de duplicaciones rematado por una inversión impar tiene longitud i≥1 con 2ⁱy≡1 módulo tres. Todas las longitudes permitidas tienen la misma paridad y la suma de 4^(−i) es a lo sumo p=4/15. Si tras t pasos faltan r inversiones impares para agotar n, la suma de las cotas para **todas** las terminaciones de ese tramo es a lo sumo

    9 · 4^(18−k−t) pʳ.

Se aplica el techo 9G² al llegar a n y la suma anterior r veces. Para v<20 y −1≤k<15 el cálculo termina el prefijo al agotar n o al llegar a max(0,30−v−k) pasos. En el primer caso usa la recurrencia de continuación y en el segundo la cota de terminaciones. Dos recorridos independientes, paso a paso y por bloques, deben producir el mismo multiconjunto de estados de corte.

Para el resto, con C=9·4¹⁸p¹², sirven las siguientes dos cotas. Se permite que se cuente dos veces la intersección de las dos colas.

    v≥20    C (16/3) [∑_{v=20}^{31} Nᵥ pᵛ + (2p)³²/(1−2p)]
    k≥15    C (4/3) 4^(−15) / (1−2p)

En la primera, 16/3 es la suma de 4^(−k) desde k=−1. En la segunda se usa Nᵥ≤2ᵛ desde cero. Los Nᵥ hasta 31 se generan exactamente y hasta 15 se cotejan siguiendo cada magnitud en sentido directo. Ambos restos se incluyen en cada columna de resultados.

| u módulo nueve | Techo de la fracción que puede recibir visita de tipo (C) |
|---|---:|
| 0 | 0,117305479 |
| 3 | 0,330345401 |
| 2 | 0,142218388 |
| 5 | 0,120804143 |
| 8 | 0,312458298 |
| 1, 4, 6, 7 | 1 |

Se usan fracciones exactas antes de promediar y se redondea hacia abajo la fracción libre. La prueba es escrita con cálculo racional en Python. El límite uniforme deja sitio para otras visitas de estos tipos, incluso en las cinco clases donde el techo es menor que uno.

```sh
python3 -B cola_ternaria_doce.py --profundidad 30 --pasos-extra 36 --contraste 15
```
