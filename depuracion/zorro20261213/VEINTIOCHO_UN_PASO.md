# Ratón y Leonas · Veintiocho pasos frente a un paso

15 de diciembre de 2026 · [Regla exacta](FECHA_DE_UN_PASO.md) · [Corte 25](ENLACE_PREVIO.md) · [Control por grupos](evidencia_un_paso_previo.txt) · [Control físico](evidencia_verificar_un_paso.txt)

**En cada uno de los 6800 padres hay una subprogresión con visita de un menor en un paso antes de bajar. El origen necesita a lo sumo 28 pasos. Ese plazo común es mínimo.** Si se dejan libres los dos relojes, el plazo común es [25](ENLACE_PREVIO.md). En ambos casos se puede alargar la espera del descenso ordinario tanto como se quiera, eligiendo una nueva subclase para cada espera.

Se conserva T en positivos, con x/2 en pares y (3x+1)/2 en impares, incluso después de 1. En r+589824t, w es el número de entradas impares en los primeros 16 pasos y c es el resto de T¹⁶(r) módulo 3. La fecha H del origen se busca desde el paso 16. Se exigen las [mismas condiciones de altura y de orden](FECHA_DE_UN_PASO.md#qué-se-fija-y-qué-se-puede-elegir) que en la regla general.

| w | c | Padres | Primer H | Palabras en el primer H |
|---:|---:|---:|---:|---:|
| 11 | 1 | 1055 | 17 | 1 |
| 11 | 2 | 1570 | 19 | 1 |
| 12 | 1 | 715 | 19 | 1 |
| 12 | 2 | 1750 | 22 | 4 |
| 13 | 1 | 270 | 22 | 2 |
| 13 | 2 | 980 | 22 | 2 |
| 14 | 1 | 60 | 25 | 12 |
| 14 | 2 | 325 | 22 | 1 |
| 15 | 1 | 5 | 25 | 4 |
| 15 | 2 | 65 | 25 | 4 |
| 16 | 2 | 5 | 28 | 25 |

Para la cota superior ni siquiera se necesita c. Cuando w va de 11 a 16 se añaden respectivamente 1, 2, 1, 2, 1 y 2 impares y se usan los plazos 19, 22, 22, 25, 25 y 28 de la [regla exacta](FechaDeUnPaso.lean). Los casos sin nuevos impares explican los adelantos de la tabla.

En r=65535 el peso es 16 y c=2. Hasta 27 sólo caben cero o un impar adicional. Con cero el único candidato es 25. Las nueve mitades cambian c a 1. Con uno, 3¹⁷/2²⁶ supera 3/2 y en el paso 27 ya estaría por debajo de uno. En el corte 28, con dos impares, funciona la familia

    n = 64356351 + 2415919104t,
    m = 61921699 + 2324522934t,
    T²⁸(n) = T(m) = 92882549 + 3486784401t,      t≥0.

Después del paso 16 el origen lee un impar, ocho pares, otro impar y dos pares. El menor está enlazado en el mismo índice t.

## Cuánto explica esta visita

Entre las 1 967 140 clases vivas al paso 25 se cuentan 357 070 con alguna visita directa F y 229 195 con visita de un solo paso **en alguna fecha desde 16 hasta 25**. Este último grupo explica el 64,18769 % de los enlaces de la primera columna y el 11,65118 % de la población viva. Si se exige llegar en un paso justo al sitio de 25 quedan 130 935. Al continuar tras el primer encuentro, la igualdad se conserva y el reloj del menor puede ser mayor que uno.

El [cruce](cruce_un_paso_20261215.jsonl) compara ambos relojes en los mismos orígenes. Las [máscaras de reloj uno](un_paso_previo_20261215.jsonl) contienen w, c, número de padres y las máscaras hexadecimales de las fechas 16 a 28. En cada máscara el bit s indica que en esa palabra se recibe una visita de un paso justo en el corte. La palabra se escribe desde su bit más significativo, con cero para par. Para contar la unión se prolongan las visitas anteriores y se descartan las clases que bajan.

## Comprobación

[VeintiochoUnPaso](VeintiochoUnPaso.lean) prueba la cota para cualquier prefijo firme de longitud 16, la firmeza de todos los padres y la obstrucción del padre 65535. El núcleo verifica que ese padre pertenece a la lista. La distribución de fechas y el cruce proceden de los [conteos por peso y resto](control_un_paso_previo.py) y del [control por enteros](verificar_un_paso_previo.py).

Con Lean 4.32.2, usar las dependencias de [la prueba por peso](PREFIJO_EN_PIE.md#cómo-se-llegó-a-la-cota) y de [FraccionPadres](RECUPERA_FRACCION.md#qué-se-verifica). Los teoremas usan a lo sumo propext, Classical.choice y Quot.sound. Para el contraste de Python se necesita la [tabla por padre](fraccion_en_pie_20261215.jsonl) y [la lista de Lean](RAMA_IMPAR.md#reproducción).

    lean -o "$directorio/VisitaEnUnPaso.olean" VisitaEnUnPaso.lean
    lean -o "$directorio/FechaDeUnPaso.olean" FechaDeUnPaso.lean
    lean -s 65536 -j 2 -o "$directorio/VeintiochoUnPaso.olean" VeintiochoUnPaso.lean
    python3 -B control_un_paso_previo.py --ruta . --tope 28
    python3 -B verificar_un_paso_previo.py --ruta . --pendientes pendientes.txt
