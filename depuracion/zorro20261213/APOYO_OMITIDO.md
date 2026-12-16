# Ratón, Leonas, Cigarras y Vicuñas · Qué apoyos se pierden

16 de diciembre de 2026 · C77, B68 y A67 · [Inducción](INDUCCION_IMPARES.md) · [Regreso](BIYECCION_RETORNO.md) · [Cruce](cruce_reloj_fuente_20261216.jsonl) · [Ejemplos](ejemplos_reloj_fuente_20261216.txt) · [Evidencia](evidencia_reloj_fuente.txt)

## Cota desde la fecha cero

En la [red de huellas](RED_HUELLAS.md) se usa T en positivos, dividiendo al par por dos y aplicando (3a+1)/2 al impar, incluso después de 1. Se admiten xₗ=9l+2 e yₗ=81l+20 para 0≤l<L y fechas 0…H. Sea v un código elegido de índice k=⌊v/2⌋<L sin conexión a un código elegido menor. Un apoyo perdido es un yₘ en su componente con m<k. El [resultado anterior](INDUCCION_IMPARES.md#por-qué-el-coste-adicional-viene-del-lado-derecho) excluye xₘ y la selección excluye m≡3,5,7 módulo 8.

**Cada apoyo perdido satisface 2v≤27m+6, luego 4k≤27m+6.** Hay tres cotas según el residuo.

| m | Cota | Ruta desde yₘ=xₗ con l=9m+2 |
|---|---|---|
| 2 módulo 4 | 2v≤27m+6 | l=4a, P lleva a 6(3a)+1 |
| 1 módulo 8 | 4v≤27m+5 | l=8a+3, D y P dan x₃ₐ₊₁, luego R da 6(3a+1)+1 |
| 0 módulo 4 | v≤9m+2 | l=4a+2, P, P y R dan 6a+3 |

Desde 6j+1 hay una hoja cuyo índice distinguido no supera j, por [AnteriorImpar.costo](AnteriorImpar.lean). Desde 6a+3 todas las hojas tienen índice a lo sumo 2a+1 por tamaño. Para cada hoja de fecha cero del apoyo, su código elegido debe ser ≥v. Si fuera menor estaría admitido y compartiría esa hoja. Así se obtienen las tres filas sin exigir l<L. La igualdad 4k=27m+6 fuerza v par y m≡2 módulo 4. [ApoyoOmitido](ApoyoOmitido.lean) certifica las cotas para todo L,H.

## La restricción ternaria

Tomar L=2ʰ⁺¹ y H≥[D(h)](PLAZO_FUENTE.md#el-máximo-propio). Sea l el [antecedente único](BIYECCION_RETORNO.md#regreso-a-un-lado-derecho) de yₘ y V(l) su código elegido. **Se cumple V(l)≥v y ν₃(4m+1)≤5.** Si V(l)<v, su origen estaría admitido y a tiempo de contactar con yₘ, contradicción. Por ello l≥k>m y el terminal asociado satisface s+1≥3m+4. Escribir 4m+1=3ᵉu, 3∤u. Si e≥6 se tendría

    729(s+1)=729·2^(e+3)u ≤ 512·3ᵉu = 512(4m+1),

incompatible con s+1≥3m+4. [AntecedenteOmitido.orden y limite](AntecedenteOmitido.lean) prueban la exclusión de 729. Un antecedente igual a v no permite usar la inducción.

## Conteo por código

En cada fila se da un voto a cada mínimo elegido de componente cuyo índice está en [2ʰ,2ʰ⁺¹). La columna «tres» restringe a yₖ para k≡3 módulo 8. Las tres siguientes cuentan dentro de esa clase. El regreso propio es a yᵦ, que puede ser diferente del menor lado de la componente.

| h | H | Elegidos pendientes | Tres | b<k | b≥L | Con apoyo perdido |
|---|---:|---:|---:|---:|---:|---:|
| 12 | 12 | 368 | 156 | 4 | 145 | 7 |
| 12 | 17 | 225 | 109 | 2 | 104 | 4 |
| 16 | 16 | 3992 | 1928 | 43 | 1827 | 129 |
| 16 | 21 | 2679 | 1330 | 23 | 1269 | 86 |
| 20 | 24 | 33336 | 17116 | 315 | 16303 | 1180 |
| 20 | 29 | 23578 | 12280 | 210 | 11729 | 816 |
| 21 | 25 | 62522 | 32417 | 599 | 30935 | 2255 |
| 21 | 30 | 44013 | 23217 | 405 | 22173 | 1613 |

Para la tabla siguiente se toma **sólo el menor apoyo** yₘ por cada v con alguna pérdida, en todas las clases. La igualdad se refiere a 4k=27m+6. La última columna incluye V(l)=v.

| h | H | Con pérdida | Igualdad | e=5 | V(l)=v | V(l)<2L |
|---|---:|---:|---:|---:|---:|---:|
| 12 | 12 | 28 | 2 | 0 | 3 | 5 |
| 12 | 17 | 17 | 1 | 0 | 1 | 2 |
| 16 | 16 | 299 | 1 | 1 | 52 | 60 |
| 16 | 21 | 192 | 0 | 0 | 26 | 30 |
| 20 | 24 | 2753 | 10 | 1 | 384 | 484 |
| 20 | 29 | 1892 | 8 | 0 | 255 | 329 |
| 21 | 25 | 5158 | 25 | 3 | 731 | 902 |
| 21 | 30 | 3646 | 9 | 0 | 497 | 617 |

Con h=20, H=24 se alcanza la igualdad en k=1079151, m=159874 y el exponente 5 en k=1804547, m=1464986. Los límites se alcanzan por separado. Los códigos pendientes siguen sin destino elegido menor bajo esta prueba.

El [orden de los antecedentes](ORDEN_REGRESO.md) permite acotar cuántos entran como lados izquierdos y [comparar los plazos por código](PLAZOS_EXTERIORES.md).

## Reproducción

D contiene los archivos p con las ocho combinaciones de altura y suplemento de [Control de sumideros](CONTROL_SUMIDEROS.md#reproducción). Se coteja cada SHA-256. En esta carpeta y con los módulos Lean anteriores en LEAN_PATH, usar

    set -eu
    R=$(mktemp -d)
    export LEAN_PATH="$R:$LEAN_PATH"
    lean --version
    for n in RelojFuente HojasFuente TechoFuente MaximoFuente BordeFuente PlazoFuente RetornoElegido BiyeccionRetorno ApoyoOmitido AntecedenteOmitido RetornoTres
    do
        lean -j1 -o "$R/$n.olean" "$n.lean"
    done
    python3 -B control_reloj_fuente.py "$D" "$R/cruce" "$R/ejemplos" --tope 131072 --altura 18
    cmp "$R/cruce" cruce_reloj_fuente_20261216.jsonl
    cmp "$R/ejemplos" ejemplos_reloj_fuente_20261216.txt

El [control independiente](control_reloj_fuente.py) itera T hasta el primer regreso, coteja 98 304 entradas y 131 072 inversas, comprueba los máximos hasta h=18 y descarta cada testigo de ausencia permitiendo la mitad entera sin condición. Reutiliza las componentes ya contrastadas por dos implementaciones y examina 170 713 filas de pendientes. Las tablas son conteos exactos de esos archivos. El primer regreso fuera del rango aún puede tener otras conexiones por bajadas.
