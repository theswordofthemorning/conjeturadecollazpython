# Ratón y Leonas · Qué cubren los treinta prefijos

15 de diciembre de 2026 · [De dónde salen](MINIMOS_EXTREMOS.md) · [Unión anterior](CRUCE_NIVELES_PIP.md) · [Filas](treinta_calendarios_20261215.jsonl) · [Cruces](cruce_treinta_calendarios_20261215.jsonl)

**Diez progresiones admiten una primera fecha afín explícita para todos sus índices. En las otras veinte la misma fórmula resuelve exactamente la mitad y se demuestra la ausencia de F hasta esa fecha en la otra mitad.** Las treinta filas son disjuntas y pertenecen a 25 padres. La cobertura contabilizada de reducciones a menores llega al 37,78060 % de los 6800 padres.

## El calendario

Usar T y la visita afín F de [los cinco restos](CINCO_EXTREMOS.md). Para cada clase del [primer corte posible](MINIMOS_EXTREMOS.md) tomar h=H−2 y b el resto del origen módulo 9·2ʰ. Sea c el término de la fila, d=(8b+c)/9, n=b+9·2ʰt y m=d+2^(h+3)t con t natural. Calcular

    a=v₂(Tʰ(n)+1),   Z=T^(h+a)(n),   J=h+a+2.

El origen lee a impares y luego un par. En cada fila Z≡2 módulo 3. Si Z es múltiplo de cuatro la salida es PP. Si es dos módulo cuatro es PI. La potencia de tres por la que se traslada Tʰ(n) es impar. Para cada a se tiene un resto de t módulo 2^(a+2) por cada salida.

* En las diez filas completas la primera F es J para ambas salidas.
* En las otras veinte la primera F es J en PP. Allí el único visitante menor es m con reloj J+3. En PI no hay F hasta J. La masa de cada salida es la suma de 2^(−a−2) sobre a≥0, igual a 1/2.

## Qué decide la diferencia entre las filas

Las treinta cumplen las [dos condiciones de estabilidad](CINCO_EXTREMOS.md#por-qué-nadie-se-adelanta). Cuando el menor llega al sitio superior, su altura inicial es 3Tʰ(b)+2. Son nueve filas. El sitio inferior adicional (Tʰ(b)−2)/3 recibe una visita de reloj cero. Los dos vecinos dan una terna completa.

En las otras 21 filas el menor llega al lado izquierdo. Sólo en b=23766463 y h=24 se encuentra también una visita a la derecha. El visitante 16919679 llega a 548816633 en 14 pasos con 12 impares. En las veinte restantes el control por inversión excluye el lado derecho en el corte de estabilidad y [durante toda racha](SinDosRacha.lean). Por [faltaPI](SalidaSinDerecha.lean) queda excluida también la salida PI en J. En PP se usa la [visita forzada](FamiliasExtremas.lean).

En las diez ternas completas se aplica [fechaUniversal](FechaUniversal.lean). El centro no admite visita durante la racha y el coste impide el reloj cero en el primer par, por lo que sólo queda J. La inversión se hace desde b, incluidos los índices anteriores al representante que permitió hallar la fila.

## Cuánto era realmente nuevo

La unidad es 1/(6800·2⁴¹) de la población de padres equiponderados. Una fila de corte h contiene 2^(57−h) unidades. Si es parcial se toma la mitad. Se descuenta lo ya contabilizado en los mismos índices.

| c | Filas | Completas | Propias | Ya contabilizadas | Nuevas |
|---:|---:|---:|---:|---:|---:|
| 27 | 2 | 2 | 67108864 | 1245184 | 65863680 |
| −17 | 13 | 1 | 60129542144 | 1242683968 | 58886858176 |
| −33 | 5 | 0 | 327680 | 0 | 327680 |
| 15 | 9 | 6 | 251658240 | 35684352 | 215973888 |
| 7 | 1 | 1 | 68719476736 | 68719476736 | 0 |

La fila de c=7 ya se conocía completa. En las demás se descartan el corte binario y las seis progresiones de X−1. Se cruzan [los ocho niveles](SALIDA_OCHO.md) y [los desplazamientos](DESPLAZADOS.md) en X=T¹⁶(n). Las cuatro filas que también pasan por PIP de peso 11 son de tipo I con un impar adicional y salida PI. Las reglas que habrían dado F hasta 32 quedan excluidas por la primera fecha. Se descuentan los [niveles de PI](CRUCE_NIVELES_PIP.md) a plazo 21. En esas filas sólo caben los dos primeros niveles izquierdos.

En los padres de [radios mayores](COPA_RADIOS.md) con X apto se compara también X con X más el desplazamiento de la tabla, hasta el paso 52 del origen. En una fila parcial se fija a siempre que queden dos pasos para leer la salida. Si sólo queda una cifra o ninguna tras la racha, la probabilidad condicional de PP es exactamente 1/2. Esto se aplica separadamente a las continuaciones que ya cumplen la regla anterior. El umbral inicial de índice de los radios sólo afecta a una cantidad finita de enteros.

El aumento de 59169023424 unidades da una unión de 8827293826227/23364622090240 en los 6800 padres. Contando las reducciones exteriores a la lista resulta 10060412520263551/10133099161583616 de los positivos. Se ha demostrado el enlace a un menor en las clases indicadas. La llegada universal a 1 requiere resolver también los destinos abiertos.

## Evidencia

Tras [los módulos de las cinco filas](CINCO_EXTREMOS.md#prueba-y-contraste), [SalidaSinDerecha](SalidaSinDerecha.lean) y [TodosLosIndices](TodosLosIndices.lean), compilar [AlternasExtremas](AlternasExtremas.lean) y [FechaAlterna](FechaAlterna.lean). Con el directorio temporal y los módulos en LEAN_PATH, ejecutar

    python3 -B certificar_minimos_extremos.py --ruta . --destino "$directorio/TreintaExtremos.lean"
    (cd "$directorio" && lean -s 65536 -j 1 -o TreintaExtremos.olean TreintaExtremos.lean)
    lean TreintaCalendarios.lean
    python3 -B control_treinta_calendarios.py --ruta .
    python3 -B verificar_treinta_calendarios.py --ruta .

Lean 4.32.2 comprueba las filas del [generador](certificar_minimos_extremos.py) y [el calendario](TreintaCalendarios.lean). La cuenta de diez filas no usa axiomas. Las 30 validaciones usan propext. En `cualquierPlazo` y `treintaFechas` aparecen propext, Classical.choice y Quot.sound. La exhaustividad de la selección y las densidades quedan fuera de Lean.

El [control por índices](control_treinta_calendarios.py) suma las salidas PP admitidas y el [segundo cálculo](verificar_treinta_calendarios.py) usa X y resta PI en los radios grandes. Coinciden [las treinta filas](evidencia_treinta_calendarios.txt) y [los cruces](evidencia_verificar_treinta_calendarios.txt). Se guarda padre, h, b, d, c, indicador de fila completa, masa propia y solape. En los cinco cruces, plazo 1 designa una aplicación del calendario, con fecha física variable. La base previa se repite en cada grupo. Sólo se suman las diferencias entre copa y ambas.
