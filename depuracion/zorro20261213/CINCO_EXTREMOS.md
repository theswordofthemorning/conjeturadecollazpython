# Ratón y Leonas · Los cinco restos y el reloj más largo

15 de diciembre de 2026 · [Primer caso](TRES_PASOS_MAS.md) · [Cota del término](COTA_TERMINO.md) · [Por qué son los primeros](MINIMOS_EXTREMOS.md) · [Las dos salidas](TREINTA_CALENDARIOS.md)

**Para todo H≥42 y cada resto 0, 1, 3, 6 o 7 módulo nueve hay una progresión infinita cuya primera visita afín se produce en H. El único visitante menor tarda H+3 pasos.** En cada resto hay una construcción desde la fecha indicada abajo. Las cinco progresiones pueden escogerse con la misma fecha y con cualquier espera finita adicional antes del descenso de ambos recorridos.

Usamos T en los positivos, con T(x)=x/2 si x es par y T(x)=(3x+1)/2 si es impar, incluso después de llegar a 1. Los relojes parten de cero. El peso wᵢ cuenta los impares de las primeras i entradas. Se exige [F](MESETA_UNIVERSAL.md#qué-visita-se-admite) en n, con 0<m<n, Tʲ(m)=Tᴴ(n), v=wⱼ(m)≤w_H(n)+2 y coste 2ʲ·3^(w_H(n)+2−v)≤9·2ᴴ. En j=H+3 se fuerza la igualdad de pesos ajustados v=w_H(n)+2. La unicidad se exige en esa primera fecha entre todos los visitantes admisibles, también los de reloj menor.

| n mod 9 | c=9m−8n | Desde H | Origen b | Menor d | Corte h | K | k |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | 7 | 23 | 9426031 | 8378695 | 21 | 18 | 186229 |
| 1 | −17 | 26 | 39775231 | 35355759 | 24 | 21 | 1309317 |
| 6 | 15 | 34 | 29553268731 | 26269572207 | 32 | 29 | 494919530 |
| 0 | 27 | 34 | 24614951931 | 21879957275 | 32 | 29 | 310662211 |
| 3 | −33 | 42 | 4157856613659 | 3695872545471 | 40 | 37 | 15603602337 |

El ejemplo del resto 1 da T²⁶(39775231)=T²⁹(35355759)=76541006. Las cuatro progresiones estudiadas [antes](CUATRO_CALENDARIOS.md) compartían el término +7. Lo que se conserva al levantar una pareja con reloj extremo es el valor de 9m−8n. Ese valor puede cambiar al escoger la pareja.

## Cómo se elige el mismo origen

En cada fila tomar n=b+9·2ʰt y m=d+2^(h+3)t con t natural. Poner X=Tʰ(b), Y=T^(h+3)(d), W=wₕ(b)+2 y P=w_(h+3)(d). Los sitios se trasladan por 3ᵂt y 3ᴾt. En las cinco filas el sitio superior es tres veces el inferior más dos y su exponente es uno mayor. Ambos sitios valen dos módulo tres. Esas relaciones se conservan al trasladar.

Dado H≥h+2 poner a=H−h−2, u=min(X,Y), p=min(W,P). Escoger t con

    u+1+3ᵖt=2ᵃz,    3ᵃz≡3 (mod 4).

Se determina un único resto de t módulo 2^(a+2) porque 3ᵖ es impar. Se puede exigir z≡3^(a+1) módulo 4. Ambos caminos leen a impares y llegan a sitios de la forma 4q+2 y 12q+8. El inferior toma PI y el superior PP. Se reúnen en 3q+2 con los pesos requeridos. El paso resultante en n es 9·2ᴴ y el del menor es 2^(H+3).

## Por qué nadie se adelanta

Sea B=h+2−p. La tabla comprueba (3/2)^(K+1)>3ᴮ y que con t=k ambos caminos leen K impares. En el corte h+K se invierten los dos sitios.

* En el sitio del origen sólo se admite la identidad. Por el [árbol finito](ARBOL_FINITO.md), ninguna elección de t con a impares admite F en h+a.
* En el sitio del visitante, con su propio exponente, se exige que el único menor sea el indicado y que su reloj sea h+K+3. Se aceptan también inversas que empiezan en un número mayor o igual que el origen y crecen con exactamente la pendiente del origen. Éstas jamás proporcionan un menor. En la fila de término 27 ocurre con n+4.

Para trasladar la segunda comprobación, cualquier visita tras a>K impares se retrocede hasta K. Si a<K se aumenta el índice en un múltiplo de 2ᵃ para imponer K impares y se prolonga la visita. El traslado conserva la desigualdad estricta con el origen por el presupuesto. Al quitar el traslado, el reloj máximo fija la pendiente 2^(h+a+3), recuperando el mismo visitante. Este argumento se hace sobre el camino del menor y funciona en las dos orientaciones.

La desigualdad 9·2^(h+1)<3ᵖ se conserva tras los a impares. Impide iniciar una visita en los dos últimos pasos con reloj cero. Los dos antecesores inmediatos del sitio 3q+2 son 2q+1 y 6q+4. Ambos valen 1 módulo 3 porque 4q+2 vale 2 módulo 3. Sólo se puede llegar a ellos desde su doble. Así, toda visita final estaba dos pasos antes en uno de los sitios ya controlados. Además el primer par del origen sólo permite volver a su propio sitio anterior. Queda probada la primera fecha y la unicidad.

## Prueba y contraste

Lean 4.32.2 comprobó [las inversas](InversaExtrema.lean), [la estabilidad](ExtremoRacha.lean), [las cinco filas](CincoExtremos.lean), [la primera fecha](PrimeraExtrema.lean), [las dos orientaciones](DosSalidasExtremas.lean), [la progresión](FamiliasExtremas.lean) y [los cinco restos](ResiduosExtremos.lean). Compilar en ese orden sobre los módulos de [los cuatro calendarios](CUATRO_CALENDARIOS.md). Usar `lean -s 65536 -j 1` en la tabla. El núcleo usa sólo propext en `cinco`. En `cincoRestos` aparecen propext, Classical.choice y Quot.sound. La [espera adicional](SerieExtrema.lean) se prueba aparte en `despues`.

Si se exige únicamente un encuentro con c=7, en los 1360 padres compatibles m=(8n+7)/9 cumple T³(m)=3n+5. Usando los dos conteos de [la copa de radios](COPA_RADIOS.md) sobre T¹⁶(n) y T¹⁹(m) se obtiene alguna subprogresión en cada padre al permitir 22 pasos más. Los tres últimos son 163231, 322279 y 513439. Se miden las dos igualdades, sitio y peso ajustado. Quedan libres los visitantes anteriores. El [control](control_termino_siete.py) y su [salida](evidencia_termino_siete.txt) documentan la pista inicial. Esas reuniones no se suman a la cobertura.

    python3 -B control_termino_siete.py --ruta .
