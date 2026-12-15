# Gatas y Ratón · Del sitio físico al prefijo

14 de diciembre de 2026 · [Primeras visitas](PRIMERAS_VISITAS.md) · [Plazos óptimos](PLAZOS_FUSION.md) · [Fase 3 en SQLite](VARIACIONES.md) · [Lean](TransferenciaEscala.lean)

**Hasta el corte 1 617 916 032, la primera visita física restringida y la primera visita afín de prefijo coinciden para presupuestos de hasta quince pasos.** El corte puede preceder a una fusión arbitrariamente tardía. La prueba se aplica a todos los orígenes del marco siguiente. Por separado se contaron las clases de primera fusión hasta H=256. La [prueba de tamaño óptimo](TAMANO_VISITANTE.md) elimina el corte para presupuestos de 4 a 15. Para J de 1 a 3 se conserva el alcance de esta ficha.

## Alcance

T divide por dos en pares y aplica (3x+1)/2 en impares. Se continúa después de 1. Para n entero positivo escribimos xᵢ=Tⁱn e yᵢ=Tⁱ(n+1). Los pesos pᵢ,qᵢ cuentan las entradas impares en [0,i). Suponemos xᵢ≥n y 2 max(xᵢ,yᵢ)≤17n en 0≤i≤H, con x_H=y_H y p_H=q_H. El teorema admite cualquier fusión equilibrada en H.

Para 0≤K≤min(H,1617916032) y 0≤J≤15 se comparan las siguientes preguntas. En ambas se eligen una fecha izquierda 0≤i≤K y un número de pasos 0≤j≤min(i,J).

- **Física.** ¿Existe un entero 0<u<n con Tʲu=xᵢ?
- **Afín.** Con r=n mod 2ⁱ, ¿existen enteros 0<m<r, 0<b≤2ⁱ tales que Tʲ(m+bt)=Tⁱ(r+2ⁱt) para todo entero t≥0?

[Franjas.Escala.equivalencia](TransferenciaEscala.lean) prueba que las respuestas son iguales. Es una equivalencia acumulada. Se conserva la primera fecha cuando cae dentro del intervalo. No se exige que cada visita posterior tenga certificado en su propio sitio. Por [primerasVisitas](PrimerasVisitas.lean), también se conserva la primera fecha afín al pasar de uno a tres pasos y de cinco a quince. Permitir j>i requiere tratar aparte [las fechas 0, 1 y 4](VisitaLibre.lean).

El [recuento posterior de ventanas](CUPO_RESTO.md) conserva este dominio y extiende la equivalencia hasta K≤min(H,2⁴⁰⁹⁶).

## Dos maneras de obtener un resto grande

La primera visita física con j≤i ocurre después de la fecha 21. El [prefijo forzado](PrefijoVecinas.lean) da n≡1989627 módulo 2²¹, luego r≥1989627. Ese margen bastará hasta i=72.

Si se llega a 72 sin visita de un paso, [RestoEscala.base](RestoEscala.lean) prueba n mod 2⁷²≥6000000000000000000. Para verlo se extiende el prefijo una cifra a la vez. En cada nodo se guardan r, X=Tⁱr, A=3^pᵢ, B=2ⁱ y las coordenadas z,c del [encierro](Encierro.lean). Al añadir la cifra ε, la paridad es a=(X+εA) mod 2 y los nuevos datos son

    r+εB,    T(X+εA),    3ᵃA,    2B.

Como xᵢ=X+At y n=r+Bt con Ar≤BX, se tiene A/B≤xᵢ/n≤X/r. Se puede eliminar un nodo si X<r, si el intervalo de altura descarta la fusión o si X≡2 módulo tres y 2X≤3r. En el último caso el peso ya es al menos 14, por lo que (2xᵢ−1)/3 es un visitante menor. También se puede detener la rama si el resto ya supera el objetivo.

El [núcleo](EscalaDatos.lean) comprueba el árbol de 51 cifras adicionales. El [contraste](control_escala.py) sigue ambos sitios físicamente y continúa incluso después de superar la cota. En 72 permanecen 332 prefijos candidatos cuyo menor resto es 6048250374987340795. La compatibilidad de la envolvente no demuestra que todos lleguen a fusionarse. La cota inferior se conserva para i≥72 porque al añadir cifras altas el resto no disminuye.

## Cómo se separan las pendientes

Para p natural y 1≤q≤Q se garantiza que el mayor de 3ᵖ y 2ᑫ es al menos (G+1)/G veces el menor.

| Q | G | (a,b) con 3ᵃ mayor | (c,d) con 2ᵈ mayor |
|---:|---:|---:|---:|
| 148 | 500 | (53,84) | (41,65) |
| 1617916032 | 10000000000 | (623217985,987777136) | (397573379,630138897) |

En ambos casos ad−bc=1 y Q=b+d−1. Se comprueban las dos cotas (G+1)2ᵇ≤G3ᵃ y (G+1)3ᶜ≤G2ᵈ. Las coordenadas de (p,q) en la base de las dos columnas son dp−cq y aq−bp. No pueden ser ambas positivas porque q<b+d, ni ambas no positivas porque q>0. Por tanto, 3ᵖ/2ᑫ es producto de potencias de dos razones que apuntan en el mismo sentido, al menos una con exponente positivo. Esto da la [separación](SepararEscala.lean).

Para comparar los extremos se eleva al cuadrado conservando un intervalo entero para 2⁹⁶·3ᵖ/2ᵉ. Al incorporar una cifra del exponente se multiplica por 1 o 3 y se reajusta e redondeando los extremos hacia fuera. [CotaEntera](CotaEntera.lean) demuestra que el intervalo contiene al valor exacto. Independientemente, [Python](control_escala.py) parte de 3/2 y 4/3 y actualiza los extremos por mediantes con intervalos de 256 cifras binarias fraccionarias. El límite Q es suficiente. No se ha probado que sea el último posible.

## Paso de un visitante a toda la clase

Por la reducción física de quince a cinco pasos basta tratar j≤5. Si existe una visita de un paso antes o en 72 y el corte lo permite, se usa esa visita. En los demás casos se usa la visita suministrada por la hipótesis o por la reducción. Para una visita en i≤72 se toma G=500. Para i>72 sin visita de un paso hasta 72 se toma G=10¹⁰. En ambos casos

    32G < n,     (G+1)i < 3r.

Sean p el peso izquierdo y a el de la visitante. Se tiene p≥14, a≤j≤5. Escribimos D=3ᵃ, W=2ʲ, b=W·3^(p−a). El cociente b/B es 3^(p−a)/2^(i−j) y le corresponde la separación demostrada. Las dos estimaciones de [CostoEscala](CostoEscala.lean) son

    W Tʲu ≤ D(u+W),
    (3r−i) B X ≤ 3r A r.

La primera se obtiene por inducción en j. Para la segunda, hasta i el representante mínimo está por encima de su suelo r porque Tᵏr/r≥Tᵏn/n. En un paso par se conserva la razón de la pendiente al valor físico. Para un paso impar basta usar (3r−k−1)(3Tᵏr+1)≤3(3r−k)Tᵏr.

Si (G+1)B≤Gb, usando An≤B xᵢ y Tʲu=xᵢ resulta bn≤B(u+W). Implicaría n≤GW porque u<n, imposible. Por tanto (G+1)b≤GB, en particular b<B.

Para invertir en el representante mínimo se escribe u=w+Wv con w<W y Y=Tʲw. Por la primera estimación Y<2D≤486<X. Como Y+Dv=X+At, se puede restar 3^(p−a)t a v y obtener un entero m>0 con Tʲm=X. La palabra de j pasos se conserva al sumar múltiplos de W. Usando Dm≤WX, la segunda estimación y Db=WA se obtiene

    (3r−i) B m ≤ 3r b r.

Si m≥r, las desigualdades anteriores implicarían 3r≤(G+1)i. Así, m<r y queda demostrado Tʲ(m+bt)=Tⁱ(r+Bt) para todo t natural. El recíproco consiste en elegir el levantamiento del propio n.

## Censo y preguntas de Fase 3

Se fija H y se toma un voto por clase módulo 2ᴴ de **primera** fusión equilibrada que cumple el marco. La tabla da el primer corte que cubre toda la población para cada presupuesto. Las dos últimas columnas miden las preguntas pendientes una fecha antes de la cobertura con cuatro y cinco.

| H | Clases | J=1…3 | J=4 | J=5…15 | Quedan con 4 | Quedan con 5 |
|---:|---:|---:|---:|---:|---:|---:|
|172|23176397941|168|112|112|24196|9200|
|191|2154496163767|187|150|150|7918|1984|
|210|164999656655593|206|169|169|31506|6336|
|229|12920597723490142|225|177|177|331560|73728|
|248|1015991275206342846|244|196|196|1940856|309120|
|256|7841782021137826515|252|196|196|14879896|2369920|

En estas seis fusiones se alcanza H−4 para J=1. En 191 y 210 también se alcanza H−41 para J=4 y 5. Las otras cuatro se cubren antes. El censo completo hasta H=256 sólo tiene además las [seis poblaciones anteriores](PLAZOS_FUSION.md#contraste-de-fase-3).

### A/B/C/D al mover el corte

El corte inicial es 26. En cada pareja la primera regla es la fórmula y la segunda amplía el presupuesto. A y B miden la fórmula en los cortes inicial y final. C y D miden la unión en ambos cortes. Los totales por H son los de la tabla anterior. En las tres series A=0, de modo que la comparación de los pendientes también muestra el efecto de la regla añadida en la fecha 26.

| J | H | K | A | B | C | D | Quedan en 26 | Quedan en K |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
|1/4|172|112|0|23175744631|0|23176397941|23176397941|0|
|1/4|191|150|0|2154492171130|0|2154496163767|2154496163767|0|
|1/4|256|195|0|7841781209944979822|0|7841782021122946619|7841782021137826515|14879896|
|1/4|256|196|0|7841781384673778811|0|7841782021137826515|7841782021137826515|0|
|1/4|256|251|0|7841781985181600883|0|7841782021137826515|7841782021137826515|0|
|1/4|256|252|0|7841782021137826515|0|7841782021137826515|7841782021137826515|0|
|4/5|191|149|0|2154496155849|29420987156|2154496161783|2125075176611|1984|
|4/5|191|150|0|2154496163767|29420987156|2154496163767|2125075176611|0|
|4/5|256|28|0|7506866852171723135|107133932312396972|7614000784484120107|7734648088825429543|227781236653706408|
|4/5|256|66|0|7840331761709993427|107133932312396972|7841063398270616707|7734648088825429543|718622867209808|
|4/5|256|164|0|7841782018892902059|107133932312396972|7841782020680602323|7734648088825429543|457224192|
|4/5|256|195|0|7841782021122946619|107133932312396972|7841782021135456595|7734648088825429543|2369920|
|4/5|256|196|0|7841782021137826515|107133932312396972|7841782021137826515|7734648088825429543|0|
|1/15|256|195|0|7841781209944979822|107133932312396972|7841782021135456595|7734648088825429543|2369920|
|1/15|256|196|0|7841781384673778811|107133932312396972|7841782021137826515|7734648088825429543|0|

En H=256 y K=195 la fórmula de cuatro pasos deja 14879896 preguntas. Con el quinto se resuelven 12509976 de ellas y quedan 2369920. Las dos decisiones requieren 175 cifras binarias. En K=196 las dos son constantes. El adelanto del quinto paso alivia la búsqueda intermedia aunque no adelanta la fecha de cobertura total de estas seis poblaciones.

### Cómo se cuentan las preguntas

El [cálculo](control_escala_fase3.py) usa la [cota del suelo](control_picos.py) hasta 256. Si la pendiente S=3ᵖ/2ⁱ es menor que uno, se comprueba S·(1+1/(3·1989627))ⁱ<1, incompatible con el suelo. El techo exige 2·3^max(p,q)≤17·2ⁱ. Para comprobar que el término aditivo no rebasa el techo en las palabras admitidas se propagan por separado máximos de U y V en

    2ⁱxᵢ=3ᵖn+U,    2ⁱyᵢ=3ᑫn+V.

Se comprueba la cota en n=1989627 para todo estado con continuación viable. Las razones decrecen al aumentar n. Sólo cuentan las palabras cuya primera fusión equilibrada sucede exactamente en H. Cada palabra de paridades izquierdas de longitud H corresponde a una única clase módulo 2ᴴ porque la nueva cifra invierte la paridad siguiente.

Se guarda la fecha i, el peso p, z=1+p−q y la diferencia c del encierro, que vale yᵢ−3xᵢ si z=0 y 3^(z−1)yᵢ−xᵢ en otro caso. Para las visitas se añaden xᵢ módulo 243 y las primeras fechas con J=4 y 5. Desde el resto ternario se invierte por 2u y, si u≡2 módulo tres, por (2u−1)/3. Cinco cifras ternarias bastan porque cada inversión consume a lo sumo una.

En i>21 se compara la mayor ganancia 3ᵃ/2ʲ de esas ramas con 3ᵖ/2ⁱ. Se acierta si la primera es estrictamente mayor. En efecto, los exponentes hasta 256 admiten G=1000 por comprobación entera directa. Valen 32G<n y (G+1)i<3r. La inversión admisible también existe sobre X porque p≥14, así que X≡xᵢ módulo 243. El argumento de coste anterior da m<r cuando b<B y descarta u<n en la otra dirección.

El segundo cálculo añade cifras altas a los dos representantes físicos, enumera las paridades de la visitante con [por_clases](control_cinco_fase3.py) y agrupa sólo después de calcular el paso. Se cotejan los histogramas conjuntos de las tres primeras fechas y los totales de [contar](control_picos.py) para todo H≤256. En las seis primeras poblaciones se cotejan además los pesos de `fase3ramas` en [afirmaciones.db](../../afirmaciones.db). Los conteos son exactos en Python. Lean certifica la transferencia y la reducción de presupuestos que permiten interpretarlos.

### Lectura y reproducción

Las series `abc_escala_cuatro`, `abc_escala_cinco` y `abc_escala_quince` cruzan los presupuestos 1/4, 4/5 y 1/15. Las [seis poblaciones nuevas](escala_20261214.jsonl) usan 59859 nodos en `fase3arbol`, 245 filas en `fase3variaciones` y 227 cruces en `fase3abcd`, incluidos los 44 cortes añadidos para [el adelanto de cuatro](ADELANTO_CUATRO.md#visitas-por-clase-de-origen). El [lector](arbol_fase3.py) comparte subárboles iguales. Cada hoja se detiene en la primera visita de un paso y pesa el número de caminos hasta ella multiplicado por el de sufijos viables hasta H. Dos paridades que llegan al mismo hijo cuentan por separado.

Una decisión constante requiere cero cifras. En otro caso se busca el mayor nivel i desde el que aún hay respuestas distintas. Hacen falta y bastan i+1 cifras por la correspondencia entre paridades y restos. El [control de los cruces](control_abcd.py) recalcula las masas y precisiones desde las hojas. Para H=256 el resto del ejemplo siguiente deja 46 continuaciones pendientes en 195 y ninguna en 196.

Desde esta carpeta, con la base generada, se pueden reproducir el [control de la cota](evidencia_escala.txt) y el [censo](evidencia_escala_fase3.txt).

```bash
python3 -B control_escala.py --hasta 1617916032
python3 -B control_escala_fase3.py --base ../../afirmaciones.db --hasta 256 --salida /tmp/escala.jsonl
cmp /tmp/escala.jsonl escala_20261214.jsonl
python3 -B consultar.py --abcd --serie abc_escala_cinco --indice 256
python3 -B consultar.py --serie abc_escala_cinco --indice 256 --plazo 195 --detalle --resto 82725566369327269974432454353456648197419993425941872139259
python3 -B verificar_variaciones.py --solo-base
```

Con [PrimerasVisitas](PrimerasVisitas.lean) y [PlazosFusion](PlazosFusion.lean) ya compilados en LEAN_PATH, el orden de los módulos es EscalaDatos, RestoEscala, CotaEntera, SepararEscala, CostoEscala y TransferenciaEscala. Lean 4.32.2 informa en `#print axioms` a lo sumo propext, Classical.choice y Quot.sound. Para K arbitrario se conoce [desde qué levantamiento](LEVANTAMIENTOS.md) basta la rama. Queda abierto si se puede empezar siempre en cero.
