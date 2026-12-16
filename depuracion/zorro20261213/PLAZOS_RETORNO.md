# Ratón, Leonas, Cigarras y Vicuñas · La frontera de 129 bits

16 de diciembre de 2026 · C60, B51 y A50 · [Dos ventanas](RETORNO_VENTANAS.md) · [Base de 42 bits](LEVANTAMIENTO_QUINCE.md) · [Evidencia](evidencia_retorno.txt)

## Resultado

Sea B=604 731 407 530 069. Es el testigo que descarta 41 bits en la primera de las [seis bases](VENTANAS_HUELLA.md#resultado-y-alcance). Usamos T(n)=n/2 en pares positivos y (3n+1)/2 en impares positivos, continuando después de 1, con xₖ=9k+2 e yₖ=81k+20. Para k≥2²⁰ ponemos h=⌊log₂ k⌋ y H(k)=⌊6h/5⌋.

**El menor exponente d para el que todos los índices k=B+2ᵈt, con t entero positivo, quedan cubiertos por huellas al plazo propio es 129.** La regla restringida de [visita o corte](CINCUENTA_PESO.md#plazos-y-exponentes) tiene mínimo 134 en esta base.

La cobertura exige apoyo de ambos lados, o cruce de sus huellas y apoyo de uno de ellos. El apoyo se obtiene contra un lado de algún índice l<k, incluido 0, usando el plazo de k. La garantía desde d=129 está demostrada en Lean. Para excluir los exponentes menores basta uno de dos testigos que dan resultado negativo con d=128. Las dos exclusiones son cálculos externos independientes de la formalización de la implicación. No se supone que los índices menores lleguen a 1 para decidir si existe un encuentro.

## El mismo final impar

Sea q≡16 módulo 27 y 3q+1<2xₖ. Un punto 8q+5 en la cadena de bajadas permite alcanzar un extremo anterior con reloj cero. Para a+1=2ʳv, v impar, se define F(a)=3ʳv. La clave es la igualdad

    F(3q+2) = 3F(q) = F(2q+1).

En efecto, las cantidades a+1 correspondientes son 3(q+1) y 2(q+1). Se usan las [reglas de la huella](HUELLAS_PREFIJO.md#cadenas-decrecientes) de la forma siguiente.

- Si el final común es 3 módulo 4, se baja por D y P de 8q+5 a 6q+4 y a 3q+2. La salida U da 6q+5≡20 módulo 81, estrictamente menor que yₖ.
- Si el final común es 1 módulo 4, se baja por V, P y V pasando por 4q+2 y 2q+1 hasta q. La primera V es legal porque F(8q+5)=3(4q+3)≡1 módulo 4. Para q impar, I da (3q+1)/2≡2 módulo 9, menor que xₖ. Para q par se baja a q/2, coprimo con 3, y el [corte anterior](HUELLAS_PREFIJO.md#corte-por-un-único-valor) da un extremo izquierdo de valor a lo sumo q+1<xₖ.

Esto resuelve las dos posibilidades sin imponer una cota a la valoración binaria de q+1.

## Aplicación a B

En fecha 121, los lados de B se reúnen en 100 868 295 439 783 385 con pesos 79 y 77. Para k=B+2¹²⁹t, t≥0, la imagen común es

    z = 100868295439783385 + 2⁸·3⁸¹ t.

La cadena DVD va desde z hasta 8q+5, donde

    q = 3546151011554884 + 3⁸³ t.

El primer paso D da 75 651 221 579 837 539+192·3⁸¹t, de residuo 3 módulo 16. Su final impar es 1 módulo 4, lo que autoriza V. La última D da el punto indicado. Se cumplen q≡16 módulo 27 y 3q+1<2xₖ en los términos constantes y en las pendientes. [ComunesVentanas](ComunesVentanas.lean) demuestra el apoyo de ambos lados desde cualquier plazo de al menos 121. Para t>0 se tiene h≥129. El resultado para todo d≥129 se sigue por inclusión de períodos.

## Cuatro plazos mínimos

Fijamos k=B+2¹²⁸u. En cada fila, F es el primer plazo común de cobertura, H es el plazo adaptativo, A el plazo usado para construir el objetivo P con los dos lados de k y J el mayor reloj del visitante cuya ausencia de contacto se certificó contra P. Para confirmar F se exhibe además un encuentro con ambos relojes a lo sumo F.

| u | h | H | A | J | F | Cobertura al plazo H |
|---:|---:|---:|---:|---:|---:|---|
| 495 | 136 | 163 | 163 | 6 | 7 | Sí |
| 603 | 137 | 164 | 167 | 167 | 168 | No |
| 851 | 137 | 164 | 184 | 184 | 185 | No |
| 885 | 137 | 164 | 164 | 48 | 49 | Sí |

En las dos filas negativas el mismo índice sirve para cada d≤128 sustituyendo t por 2^(128−d)u. La visita a un índice menor se recupera 4 y 21 pasos después de H, respectivamente. [PlazosRetorno](PlazosRetorno.lean) comprueba los plazos propios, los certificados positivos y, bajo las exclusiones explícitas, las cuatro equivalencias y el mínimo de 129 bits.

| u | Camino desde k | Índice l del visitante | Camino desde l |
|---:|---|---:|---|
| 495 | x en 0 | 166172634377440332304962252962682464760542 | y en 7, DVPDDVDI |
| 603 | ambos en 168, DI | 77268370502914421527859135261896432004966 | y en 0 |
| 851 | ambos en 185, DDDI | 248703363441793818762765896170881319428288 | x en 0 |
| 885 | ambos en 25, VDDVDDPD | 99032176043121006121139120295827018523515 | y en 49, VDDVPV |

En u=495 la cobertura se completa porque x en 7 con DVPVD e y en 3 con DVDDDD se reúnen en 1 821 203 626 965 760 837 624 357 836 338 531 439 840 895. En u=885, aunque el visitante alcanza también un objetivo en 151 pasos, la huella desde el paso 49 ya da apoyo. El cambio entre J=48 y J=49 se mantiene al acortar A de 164 a 25.

## Contraste externo

Se calcula la [ventana del mínimo](VENTANAS_HUELLA.md#ventanas-para-el-mínimo) para un plazo visitante máximo de A. Se conserva, para cada mínimo m, el menor i que da un sufijo de visitante compatible con P. Desde esos mínimos se usa la [ventana del origen](RETORNO_VENTANAS.md#la-ventana-del-origen). La búsqueda recorre hasta A−i pasos en el prefijo del visitante. Una fila con j+i≤J refutaría la exclusión correspondiente.

- [Primer cálculo](retorno_ventanas.py). Ventanas por semilla, bajadas desde cada valor posible, barrido por j y p, y comprobación de T paso a paso. La banda amplia usa j/3. El ajuste por el peso reemplaza j/3 por p/3.
- [Segundo cálculo](control_retorno.py). Construcción recursiva de las huellas y [centro común](VENTANAS_HUELLA.md#dos-controles-de-las-fronteras) con radio 7, L=270 y exponentes ternarios del centro entre −1 y 117, verificados para cada semilla ampliada. Se recorre primero p, se prueban los índices l en sentido decreciente y se evalúa T por bloques de diez usando sus 1024 clases binarias. Se comprueba incluso lo descartado por el ajuste de peso y se reconstruye el encuentro real en cada positivo.

| u | Mínimos | Bandas con j | Bandas con p | Contactos retenidos | Menor j+i |
|---:|---:|---:|---:|---:|---:|
| 495 | 163 | 10502 | 6504 | 4 | 7 |
| 603 | 192 | 14001 | 8616 | 0 | — |
| 851 | 198 | 18757 | 11423 | 0 | — |
| 885 | 173 | 12035 | 7411 | 4 | 49 |
| Total | 726 | 55295 | 33954 | 8 | |

Los [mínimos](minimos_retorno_20261216.txt) se guardan como u, m, i. Los [contactos](origenes_retorno_20261216.txt) dan u, j+i, m, i, coeficiente de lado 9 u 81, l, j y p. Son descomposiciones con el menor i de cada m. Un origen puede repetirse con varios m. En el [cruce](cruce_retorno_20261216.jsonl) se cuenta una vez cada tupla de mínimo, fecha j, peso p, lado e índice anterior dentro de la banda amplia, antes de probar el recorrido efectivo. Ambas implementaciones cotejan todas las filas.

## Reproducción

Desde esta carpeta, con un directorio externo D en LEAN_PATH y los objetos indicados en [los seis mínimos](VENTANAS_HUELLA.md#reproducción), ejecutar

    lean --version
    for f in ComunesVentanas RetornoVentanas PlazosRetorno TamanoRetorno
    do
        lean -j1 -o "$D/$f.olean" "$f.lean" || exit 1
    done
    python3 -B retorno_ventanas.py tabla "$D/minimos" "$D/origenes" "$D/cruce"
    cmp "$D/minimos" minimos_retorno_20261216.txt
    cmp "$D/origenes" origenes_retorno_20261216.txt
    cmp "$D/cruce" cruce_retorno_20261216.jsonl
    python3 -B control_retorno.py "$D/minimos" "$D/origenes" "$D/cruce"
    python3 -B bordes_retorno.py raices_ventanas_20261216.txt

El [programa general](apoyo_ventanas.py) decide una orientación o la existencia de apoyo en alguna de las dos. Por ejemplo, para u=885 se puede repetir la frontera de los dos relojes con

    python3 -B apoyo_ventanas.py 301149894725030540165086528181846274668629 25 48 ambos
    python3 -B apoyo_ventanas.py 301149894725030540165086528181846274668629 25 49 ambos

Los resultados respectivos son falso y verdadero. Las [versiones y salidas](evidencia_retorno.txt) distinguen las pruebas formales de los cálculos externos. Sigue pendiente acotar las cadenas de índices que requieren prolongar el plazo en pasos sucesivos de la inducción.
