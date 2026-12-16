# Ratón y Leonas · Cuándo aporta algo otra cifra ternaria

15 de diciembre de 2026 · [Base hasta 30](ENLACES_POSTERIORES.md) · [Dos destinos](DOS_DESTINOS.md) · [Lean](PasoTernario.lean) · [Censos](evidencia_cuarto.txt)

**La primera mejora después de 9 aparece en 81.** En los 6800 padres, al paso 30 la cobertura con descensos y enlaces afines sube del 68,96622 % al 70,34840 %. La ganancia es de 1,38218 puntos. Pasar de 9 a 27 y de 81 a 243 no añade enlaces en esta población. Se mantiene el mismo origen en todos los ensayos.

## Definición y recorte

Usamos T(n)=n/2 en pares positivos y (3n+1)/2 en impares, incluso después de 1. En h pasos desde n llamamos X al valor final y w al número de entradas impares, contando desde cero. Para k≥0 sea Fₖ la existencia de m,j con v impares en los j pasos desde m, tales que

    0<m<n,    Tʲ(m)=X,    v≤w+k,    2ʲ3^(w+k−v)≤3ᵏ2ʰ.

F₂ es la F de [cierre por fechas](CIERRE_FECHAS.md). La visita se eleva a n+3ᵏ2ʰt con visitante m+2ʲ3^(w+k−v)t para todo t natural. La fórmula se obtiene por [elevación](Reinicios.lean). Las condiciones son también necesarias para una familia afín de ese paso. Como en [la rama impar](RAMA_IMPAR.md), comparar los parámetros 0 y 2ʲ fija la pendiente del visitante por igualdad de coeficientes. Si se aumenta h, se puede prolongar la reunión ya alcanzada y restringir la progresión. Por ello basta comprobar el último corte.

El margen que usamos es

    8·2ʰX < 9·3ʷn.                                                 (1)

En h=16, 19 y 30 el [primer programa](tercer_cuarto.cpp) lo comprueba en cada representante mínimo en pie. El traslado conserva (1) porque la contribución de cada incremento del índice tiene coeficientes 8 y 9 sobre el mismo factor positivo. Los descensos ya cubren las clases que dejaron de estar en pie en los cortes estudiados.

Fₖ implica Fₖ₊₁. En sentido inverso, si v≤w+k, cancelar 3 basta. Si v=w+k+1, retirar el prefijo hasta el primer impar inclusive deja un origen y de peso restante w+k y reloj i<j. Como el término aditivo es no negativo,

    3^(w+k)y ≤ 2ⁱX.

Cuando j≤h+d+1, 2ᵈ≤3ᵏ y 2ᵈ·2ʰX<3ᵏ·3ʷn, y es estrictamente menor que n y el reloj i cabe en Fₖ. El margen (1) sirve en los tres recortes siguientes.

| Paso de partida | Reloj admitido para recortar | d | Resultado |
|---|---|---:|---|
| 27·2ʰ | j≤h+4, todos | 3 | F₃ equivale a F₂ |
| 81·2ʰ | j≤h+5 | 4 | Da F₃ |
| 243·2ʰ | j≤h+7, todos | 6 | F₅ equivale a F₄ |

**Si F₄ aporta algo, necesariamente j=h+6 y v=w+4.** Los dos primeros pasos del visitante son impares. En efecto, si el primer impar aparece después del primer paso, el recorte deja i≤h+4 con peso w+3, que ya da F₃. Si el segundo impar aparece después del segundo paso, al quitar hasta él quedan a lo sumo h+3 pasos y peso w+2, que dan F₂. El control del tamaño vuelve a ser (1).

## Las nueve continuaciones

Sea r el menor representante en pie de paso M=9·2ʰ sin F₂. En el censo se comprueba que tampoco obtiene F₂ una cola posterior de la progresión. En las ramas de inversión con pendiente estrictamente menor se exige que el valor inicial ya sea menor. Una pendiente igual conserva la diferencia inicial.

Para F₄ se enumeran las inversas de Tʰ(r) con h+4 pasos y peso w+2. Cada origen u se traslada a u+2^(h+4)t al pasar a n=r+Mt. Esta lista es completa también hacia abajo. Al deshacer una palabra válida en otro índice, la diferencia del destino es múltiplo de 3^(w+2), suficiente para todas las divisiones impares. Cada inversión válida desde un positivo produce otro positivo. Restituir los dos impares iniciales exige

    U=u+2^(h+4)t,     U≡−1 módulo 9,     m=(4U−5)/9.

Hay un solo resto t módulo 9 por candidato. La inversa da dos impares y m<n por (1) y la pendiente 64/81. La unión se calcula con una máscara de nueve posiciones para evitar duplicaciones. Si al retirar todas las inversiones impares quedaran pares iniciales, quitarlos reduciría el reloj a h+3 o menos, con peso w+2 y tamaño suficiente para F₂.

| Entre las clases en pie en h=30 | Clases de paso M |
|---|---:|
| Ya tenían F₂ | 10 090 254 |
| Sin F₂ y sin extensión con F₄ | 20 716 083 |
| Con una extensión nueva | 13 858 944 |
| Con dos extensiones nuevas | 79 |
| Con más de dos | 0 |

Son 13 859 102 nuevos enlaces entre 311 175 954 extensiones todavía abiertas. La ganancia alcanza 2967 padres. Con las caídas del [corte anterior](ENLACES_POSTERIORES.md), se reducen 176345987/250675200 de las subclases de la partición fina. Quedan 297 316 852 sin enlace entre 1 002 700 800, distribuidas por los 6800 padres. El mínimo por padre es 13 120 en el resto 212383. La reducción es a un menor cuyo destino puede seguir abierto.

## Qué permanece al seguir creciendo el horizonte

Para cada H≥30 se cuentan las clases de paso 81·2ᴴ que cumplen 3^wᵢ≥2ⁱ en cada prefijo i≤H. Se da un voto a cada clase. En 30, los enlaces F₄ representan 104 671 388 de 401 988 240 clases en pie, un 26,03842 %. Ahora se heredan sólo los enlaces de 30. Por cada peso, las nueve extensiones ternarias tienen el mismo número de continuaciones binarias en pie. El [cociente de continuaciones](COCIENTE_VIVAS.md) permite comparar los pesos tras dos pasos de propagación.

Si A es el total en pie en la partición fina, B las cubiertas por F₂ hasta 30 y G las adicionales por F₄ hasta 30, se obtiene para **todo H≥30**

    (B+G)/A ≥ 10,90 %,      G/A ≥ 3,20 %,      G/(A−B) ≥ 4,44 %.

La tercera cota se prueba por separado en forma multiplicativa. Cada horizonte tiene continuaciones pendientes de peso máximo. Los pesos 29 y 30 en el corte 30 aportan 55 y una extensiones nuevas respectivamente. Es una garantía conjunta que conserva el peso de cada rama. Sigue faltando la conexión para cada origen.

## Contraste

[Primer programa](tercer_cuarto.cpp), [segundo por bloques](bloques_cuarto.cpp), [validación](control_cuarto.py), [tabla por peso](pesos_cuarto_20261215.jsonl), [por resto](por_resto_cuarto_20261215.jsonl) y [cruces](cruce_cuarto_20261215.jsonl). El segundo recalcula cada órbita y las dos inversiones finales. En 16 y 19 comprueba además cada extensión por inversión directa a los cuatro presupuestos. Se cotejaron las 54 025 filas de 30, las 24 575 de 19 y las 6800 de 16 entre ambos programas y con la tabla anterior. Con padres18.txt ordenado, un resto por línea, y despues30.txt del [censo previo](ENLACES_POSTERIORES.md) en la carpeta temporal, ejecutar

    g++ -O3 -std=c++20 -Wall -Wextra tercer_cuarto.cpp -o "$directorio/cuarto"
    g++ -O3 -std=c++17 -Wall -Wextra bloques_cuarto.cpp -o "$directorio/bloques4"
    for h in 16 19 30
    do
        "$directorio/cuarto" "$h" < "$directorio/padres18.txt" > "$directorio/cuarto$h.txt"
        "$directorio/bloques4" "$h" "$((h<30))" < "$directorio/padres18.txt" > "$directorio/bl$h.txt"
    done
    python3 -B control_cuarto.py --lab "$directorio" --ruta .

[Lean](PasoTernario.lean) verifica los recortes y el peso y reloj necesarios bajo (1). [GarantiaCuarto](GarantiaCuarto.lean) verifica las tres desigualdades sobre los coeficientes del censo. Compilar tras CierreFechas y GarantiaTreinta con Lean 4.32.2. Los listados de axiomas usan a lo sumo propext, Classical.choice y Quot.sound. La interpretación de Fₖ para k distinto de 2, el recorte de los dos impares iniciales, la máscara y el traslado de los recuentos a los coeficientes son prueba escrita y cálculo externo.
