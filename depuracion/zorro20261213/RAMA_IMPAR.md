# Ratón y Leonas · Qué ocurre cuando el árbol sigue por los impares

15 de diciembre de 2026 · [Quince restos menos](QUINCE_MENOS.md) · [Protocolo](TANDAS.md) · [Salida por ocho niveles](SALIDA_OCHO.md) · [Conteo](evidencia_rama_impar.txt)

**Resultado de C03.** Cada una de las 6800 clases pendientes deja una rama sin resolver a cualquier profundidad fija si sólo se permiten las reglas afines F, C₁ y C₂ en los cortes desde 16. En cambio, todo entero positivo abandona esa rama en tiempo finito. Podemos usar esa fecha como parte de la fórmula del encuentro. La [prueba siguiente](SALIDA_OCHO.md) obtiene un menor en infinitas progresiones de cada clase.

En positivos, T divide los pares por dos y envía el impar x a (3x+1)/2. Los relojes parten de cero y continúan después de 1. El peso w de h pasos cuenta las entradas impares de los tiempos 0 a h−1. Un encuentro a tiempos distintos da igualdad identitaria en el mapa clásico porque cada paso de T agrupa uno o dos pasos clásicos.

## Una misma condición a cada profundidad

Fijar un resto de [la lista de Ratón y Leonas](QuinceMenos.lean) módulo 589824. Para h=16+s, conservar las entradas impares desde el tiempo 16 hasta el h−1 inclusive. Equivale a exigir que 2ˢ divida T¹⁶(n)+1. Como al sumar 589824 al origen se suma la potencia impar 3^(w₁₆+2) al corte 16, hay exactamente un levantamiento r módulo M=9·2ʰ que cumple la condición. Tomamos 0<r<M. Todos los n=r+Mt, t≥0, tienen el mismo prefijo hasta h y

    Tʰ(n)=y+3ᵖt,   y=Tʰ(r),   p=wₕ+2.

La intersección de estas ramas sobre todos los s es vacía. Exigiría que un entero positivo T¹⁶(n)+1 fuese divisible por todas las potencias de dos. [RamaSalida.lean](RamaSalida.lean) prueba la equivalencia y la salida finita. La distinción de cuantificadores importa. Para cada corte hay infinitos orígenes pendientes. Para cada origen hay un corte posterior al final de su racha.

F pide un visitante b+Bt menor que r+Mt para todo t y un reloj fijo j≥0 que alcance el centro y+3ᵖt. Para c=y mod 3, las reglas C₁ y C₂ necesitan dos visitantes de ese tipo hacia los vecinos (y+3ᵖt−c)/3 y 3(y+3ᵖt)+c. Los tres objetivos tienen exponente p, p−1 y p+1 respectivamente. En esta rama c=2 desde h=17. Al primer paso par cambia a 1.

## Qué obliga una sola familia afín

Para un objetivo u+3ᵉt, evaluar en t y en t+2ʲ. La elevación de [Reinicios](Reinicios.lean) conserva las j paridades del visitante entre ambas evaluaciones. Si w es su peso desde b+Bt, entonces

    3ʷ B=3ᵉ 2ʲ,   w≤e,   B=2ʲ3^(e−w)≤M.

La desigualdad usa el orden para todo t. La coprimalidad fuerza w≤e. Así, incluso dejando libre la palabra inicial del visitante, quedan las condiciones de `Alcanza` en [RamaImpar.lean](RamaImpar.lean). [RamaAfin.lean](RamaAfin.lean) lo formaliza. Para el centro, el único origen y tiempo admisibles son el propio n y h. Para el vecino derecho no hay ninguno. El izquierdo puede tener visitas, insuficientes por sí solas para C₁ o C₂.

## Prueba del paso sin límite de profundidad

En h≥19, y≡−1 mod 27. En efecto, en tres pasos impares consecutivos el valor aumentado en uno se multiplica por 27/8. También 3y+2≡−1 mod 27. Desde el corte 16, el peso físico mínimo es 11, por lo que h≤p+3.

1. La pendiente disponible obliga a w≥3 y j−w≤6 para e=p o p+1. Si w≤2, se tendría 3^(h−5)≤9·2ʰ, falso desde 19. Si j−w≥7, entonces 2^(j+e−w)≥2^(h+4)>9·2ʰ.
2. Al retroceder desde cualquiera de los dos objetivos, supongamos que la última entrada del visitante fue par. Antes de deshacer cada uno de los tres últimos impares habría que deshacer d, f, g pares respectivamente, con d≥1 y d+f+g≤6. Para deshacer l pares y un impar desde v se exige que (2^(l+1)v−1)/3 sea entero. En las 56 posibilidades falla alguna división. El residuo inicial módulo 27 basta para las tres. Véase `seis` en [RamaImpar.lean](RamaImpar.lean).
3. La última entrada debe ser impar. Está determinada y coincide con la del centro anterior, o con la de su vecino derecho si se perseguía el derecho. Se restan uno al reloj, uno al peso y uno al exponente. La pendiente y M se dividen por dos. Queda el mismo problema en h−1 para el mismo origen.

Cuando la entrada siguiente es par, el nuevo centro y su derecho son 1 módulo 3. Sólo pueden recibir último paso par. El reloj cero excede el presupuesto. Duplicar ambos destinos devuelve los del corte previo. [RamaSalida.lean](RamaSalida.lean) prueba esta prolongación para h≥18 bajo las hipótesis del paso.

## Inicio y verificación

Cada fila cuenta un levantamiento por resto pendiente. Se admiten todos los relojes j que quepan en M, en particular hasta h+3.

| h | centros con sólo la identidad | derechos con visitante admisible | izquierdos con menor |
|---:|---:|---:|---:|
| 16 | 6800 | 0 | 3050 |
| 17 | 6800 | 0 | 1915 |
| 18 | 6800 | 0 | 1915 |

El [cálculo por inversas](control_rama_impar.py) y el [recorrido directo](verificar_rama_impar.py) concuerdan. El segundo considera desde 1 hasta M−1. Basta porque los términos constantes de los tres destinos son menores que 3ᵉ y el término aditivo de Tʲ es no negativo. En [los datos](ramas_impares_20261215.jsonl) cada fila da h, r, y, p y hasta un testigo izquierdo con origen, plazo y pendiente.

Lean 4.32.2 certifica el inicio en h=18 para la lista completa y el teorema universal desde ahí. [RamaCortes](RamaCortes.lean) comprueba el único levantamiento que prolonga dos impares, recorriendo las inversas exactas. [RamaControl](RamaControl.lean) justifica la poda j+e>h+3 y las ramas, incluidas las de reloj cero. [RamaLotes](RamaLotes.lean) evalúa el verificador sobre las 6800 filas en el núcleo. [RamaFamilias](RamaFamilias.lean) levanta el resultado a todo parámetro. [RamaFinal](RamaFinal.lean) demuestra `cerradaRatón` y `limiteRatón`. Los dos cortes anteriores se comprueban por doble conteo. Los axiomas impresos son un subconjunto de propext, Classical.choice y Quot.sound.

Por tanto una partición binaria finita que use estas reglas en el corte propio de cada nodo deja pendiente el descendiente de entradas impares. La afirmación se limita al módulo indicado, a un reloj fijo de entrada por visitante y a las tres formas de cierre. No implica una órbita divergente ni un ciclo, y permite otras divisiones, destinos o tiempos dependientes del origen.

## Reproducción

Desde la raíz con Lean 4.32.2 y Python 3. La comprobación del núcleo en cuarenta tramos toma varios minutos. La lista temporal procede directamente de Lean.

```bash
set -e
export LEAN_PATH="$(mktemp -d)"
cd depuracion/raton20261212
for i in Salidas PuenteFases Contraofensiva
do
    lean -o "$LEAN_PATH/$i.olean" "$i.lean"
done
cd ../zorro20261213
for i in Reinicios TresCimas QuinceMenos AlturaVecinas RamaImpar RamaCortes RamaControl RamaFamilias RamaAfin RamaSalida RamaLotes RamaFinal
do
    lean -j3 -s 65536 -o "$LEAN_PATH/$i.olean" "$i.lean"
done
printf 'import QuinceMenos\n#eval QuinceMenos.pendientes\n' > "$LEAN_PATH/Lista.lean"
lean "$LEAN_PATH/Lista.lean" > "$LEAN_PATH/pendientes.txt"
python3 -B control_rama_impar.py --salida "$LEAN_PATH"
cmp ramas_impares_20261215.jsonl "$LEAN_PATH/ramas_impares_20261215.jsonl"
python3 -B verificar_rama_impar.py --datos ramas_impares_20261215.jsonl --pendientes "$LEAN_PATH/pendientes.txt"
```

La [extensión a todo reloj del visitante](RACHAS_SIN_TOPE.md) cuantifica la fracción que queda abierta en esa rama aun sin exigir fórmulas afines.
