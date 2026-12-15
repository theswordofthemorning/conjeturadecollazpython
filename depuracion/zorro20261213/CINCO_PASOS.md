# Gatas y Ratón · Un quinto paso en el mismo sitio

14 de diciembre de 2026 · [Tabla A/B/C/D](TABLA_FASE3.md) · [Censo anterior](FINAL_VECINAS.md) · [Lean](VisitaCinco.lean)

La consulta de los 75 casos exclusivos de `abc_afines` a fecha 27 reveló **un único resto en 26 cifras**, 48126971. Para todo n=48126971+2²⁶t, t entero no negativo, sirve el visitante

    m=36587687+51018336t,     0<m<n,     T⁵m=T²⁶n.

Ningún visitante positivo menor que n alcanza **ese sitio** en cuatro pasos o menos. Pueden existir visitas físicas a otros sitios, incluso anteriores. La fórmula se obtuvo tras ver H=107. La transferencia se mide en una población distinta, H=126.

En [las dos firmas](ADELANTO_QUINTO.md) se prueba que el patrón de diferencia seis y el inicio cero valen para cualquier primera visita que requiera el quinto paso. La detección local necesita cuatro cifras ternarias con el filtro de altura indicado.

## Por qué cinco

En positivos usamos T par igual a x/2 y T impar igual a (3x+1)/2. Se continúa tras 1. Si x=81s+20, s≥0 entero, se tiene

    32s+7 → 48s+11 → 72s+17 → 108s+26 → 54s+13 → 81s+20.

El mínimo origen que alcanza x en j≤4 es 48s+11. Para verificarlo se invierte cada capa con 2u y, si u≡2 módulo tres, (2u−1)/3. Otra comprobación es enumerar las paridades de las primeras cuatro entradas. [Lean](VisitaCinco.lean) descompone los cinco valores de j, prueba el mínimo y certifica la separación siempre que 32s+7<n≤48s+11.

Para decidir en el prefijo, sea n=r+2ⁱt, 0≤r<2ⁱ y t≥0. Sean X=Tⁱr=81s+20 y p=d+4 el peso de las i entradas izquierdas, con d≥0. Se imponen

    32s+7 < r ≤ 48s+11,     32·3ᵈ ≤ 2ⁱ ≤ 48·3ᵈ.

Al levantar el prefijo se sustituye s por s+3ᵈt. Las dos desigualdades se conservan y el visitante de cinco permanece menor en toda la clase. Para i=26, X=92612585, p=17 y s=1143365. El menor de hasta cuatro es ya 54881531+76527504t. El teorema `prefijo` vale sin condiciones sobre el recorrido derecho. En la prueba de transferencia se exige además Tⁱ(r+1)=X+6 e igualdad de pesos, el patrón observado en la primera aparición. Esas dos condiciones se conservan también en toda la clase.

## Medición emparejada

Se toman las primeras fusiones equilibradas de n y n+1, con xᵢ=Tⁱn≥n y 2 max(xᵢ,Tⁱ(n+1))≤17n hasta H inclusive. Cada clase módulo 2ᴴ pesa uno dentro de H. La [regla afín](FINAL_VECINAS.md#qué-se-midió-hasta-h107) exige en alguna fecha i del prefijo una familia de visitantes menores de j≤i pasos que sirva para todos sus levantamientos. J es el presupuesto máximo permitido para j. El plazo indica la última fecha i admitida. No es un presupuesto para el visitante.

En `abc_cinco`, A y B usan J=4, C y D usan J=5. El corte inicial es 26. En `abc_cinco_forma` se añade a J=4 sólo la regla de diferencia seis con la separación anterior. Da **exactamente las mismas uniones por clase** en los cortes estudiados. En `abc_uno_cuatro` y `abc_cinco_doce` se comparan respectivamente 1 con 4 y 5 con 12.

| H | Corte | N | A | B | C | D | Quedan al final | Cambio |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
|107|28|6077|0|5844|75|5919|158|0|
|107|45|6077|0|5846|75|5923|154|2|
|107|47|6077|0|6064|75|6069|8|−70|
|107|66|6077|0|6077|75|6077|0|−75|
|126|28|481280|0|461379|6383|467762|13518|0|
|126|45|481280|0|461567|6383|468138|13142|188|
|126|47|481280|0|480034|6383|480512|768|−5905|
|126|64|481280|0|480040|6383|480524|756|−5899|
|126|66|481280|0|481229|6383|481256|24|−6356|

En H=107, 72 de los 75 primeros alcanzan la regla de un paso en i=47 y los otros tres en i=66. En H=126 aparecen 6383 ventajas iniciales en 26, otras 188 en 45 y ocho en 64. En i=66 sólo 27 siguen siendo exclusivas. Aunque la forma aparece en 92233 clases hasta esa fecha, 92206 tienen también un certificado de cuatro pasos. La unión requiere 64 cifras bajas para decidir en esta población. Las dos primeras fusiones, 80 y 88, aportan 6 y 46 clases. Todas empiezan a admitir la visita en 28 para los cuatro presupuestos.

## Controles y límites

El [cálculo](control_cinco_fase3.py) y la [salida](evidencia_cinco_fase3.txt) amplían el [conteo por franjas](FRANJAS.md). Las dos enumeraciones de pesos y distancias coinciden en todos los plazos hasta 126. Como en el censo original, el control entero `piso` excluye una pendiente izquierda inferior a uno. La primera fusión obliga a las 21 entradas iniciales conocidas. Cada prefijo viable tiene n≥1989627. Para comprobar el techo se mantienen máximos separados de U,V en los numeradores 3ᵖn+U y 3ᑫn+V de denominador 2ⁱ. Al leer paridad a se actualiza U a 3ᵃU+a2ⁱ e igual en el otro lado. Verificar el techo a n=1989627 con esos máximos basta para todos los n mayores por la cota de pendientes. Las palabras de ambos lados quedan determinadas por la palabra izquierda y cada palabra da una clase.

En [la proyección guardada](cinco_20261214.jsonl) cada resto de 66 cifras conserva el número exacto de sufijos que llevan a su primera fusión en H. Los 5398 registros representan 487409 clases repartidas entre cuatro H. Para los tres H anteriores se cotejan las multiplicidades con los orígenes de `abc_afines` en SQLite. Para 126 el conteo por representantes de los estados es independiente de la proyección.

Se revisan los 24752 prefijos distintos hasta i=66 mediante inversión y, por separado, recorriendo las clases del visitante módulo 2ʲ. En cada prefijo materializado se conserva la primera fecha de cada regla. El valor 67 es una marca de ausencia **hasta 66**, sin atribuir éxito en 67. Las primeras fechas coinciden para J=1 y 4, y para J=5 y 12. La observación sólo concierne a primeras visitas afines acumuladas en estas clases y fechas. El censo y la transferencia son computacionales. Lean 4.32.2 certifica la separación individual y su levantamiento. Los seis `#print axioms` devuelven sólo propext y Quot.sound.

```bash
python3 -B control_cinco_fase3.py --hasta 126 --base ../../afirmaciones.db --salida /tmp/cinco_20261214.jsonl
python3 -B consultar.py --abcd --serie abc_cinco --indice 126
```

## Continuación de las 51 clases

La población se fija en la fecha 66 antes de mover el reloj. Se recuperan de `fase3prefijos` los 51 restos de H=126 con `cuatro=67`. Cada uno tiene una sola continuación a 126. Se conservan incluso los 27 que ya tienen visita en cinco. Se verificaron el suelo, el techo, el primer retorno R=121 y la primera fusión H=126 en todos sus representantes. La primera visita se volvió a calcular desde el origen con las dos inversiones.

| Presupuesto inicial y ampliado | Plazo inicial | Plazo nuevo | A | B | C | D | Quedan al final | Cambio |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|1 y 4|66|84|0|0|0|0|51|0|
|1 y 4|66|85|0|0|0|51|0|51|
|1 y 4|66|102|0|0|0|51|0|51|
|1 y 4|66|103|0|51|0|51|0|0|
|3 y 4|66|85|0|0|0|51|0|51|
|4 y 5|66|84|0|0|27|27|24|0|
|4 y 5|66|85|0|51|27|51|0|−27|

Los 51 comparten una primera visita de cuatro pasos en i=85, con p=54, q=55, y=3x+11 y x≡20 módulo 27. El visitante del prefijo es (16X−23)/27+16·3⁵¹t. En 103 la primera visita de un paso usa (2X−1)/3+2·3⁶⁴t, con p=65 y X≡11 módulo 27. También es la primera si se admiten dos o tres pasos. Las 24 que seguían sin visita de hasta doce en 66 la obtienen por primera vez en 85. El menor representante de las 51 clases es 2215534865694264016514680214960102395.

**Por tanto, en la población completa de H=126 el primer corte de cobertura total es 103 para J=1,…,3 y 85 para J=4,…,12.** Fuera de las 51 clases, un paso ya servía en 66. En las 51 se midieron J=1,2,3,4,5,12. Los presupuestos intermedios quedan entre 4 y 12 por inclusión. Esto muestra dónde termina la coincidencia entre J=1 y J=4 observada hasta la fecha 66. El resultado es un conteo finito.

[Control](control_tardias_fase3.py) · [Salida](evidencia_tardias_fase3.txt) · [Particiones](tardias_20261214.jsonl). Reproducir desde esta carpeta con `python3 -B control_tardias_fase3.py --base ../../afirmaciones.db --salida /tmp/tardias_20261214.jsonl`. En [plazos de fusión](PLAZOS_FUSION.md) la separación vuelve a aparecer en 145 y 164, y se hallan los dos plazos uniformes óptimos. La repetición a distancia 19 fuera del censo sigue abierta.
