# Gatas, Ratón y Perdices · Cuatro pasos antes del retorno

14 de diciembre de 2026 · [Franjas](FRANJAS.md) · [Censo anterior](FINAL_VECINAS.md) · [Recorrido](RECORRIDO.md)

## La visita y su alcance

En los positivos usamos T(x)=x/2 para x par y T(x)=(3x+1)/2 para x impar. Se continúa tras 1. Escribimos xⱼ=Tʲ(n), yⱼ=Tʲ(n+1). Los pesos pⱼ y qⱼ cuentan entradas impares de cada lado en 0,…,j−1. Un retorno es una fecha R>0 con p_R=q_R e y_R=x_R+1. No interviene una ley de probabilidad.

**Teorema.** Sean n>1 y R un retorno. Supongamos n≤xⱼ y 2 max(xⱼ,yⱼ)≤17n para 0≤j≤R. Antes del primer retorno, en un paso i≥28, se cumplen simultáneamente

    qᵢ=pᵢ+1,    yᵢ=3xᵢ+11,    xᵢ≡20 (mod 27),    500xᵢ≤761n.

Si xᵢ=27s+20, entonces **m=16s+11** cumple T⁴(m)=xᵢ y 0<1000m<902n. En efecto, los cuatro pasos son

    16s+11 → 24s+17 → 36s+26 → 18s+13 → 27s+20.

El reloj i sólo usa el prefijo leído. Con r=n mod 2ⁱ, X=Tⁱ(r) y b=16·3^(pᵢ−3) se tiene incluso

    5i<r,    m₀=(16X−23)/27,    0<m₀<r,    0<b<2ⁱ,
    T⁴(m₀+bt) = Tⁱ(r+2ⁱt)    para todo t≥0 entero.

En particular, si n≥1 y en H hay fusión equilibrada (x_H=y_H y p_H=q_H) bajo el mismo suelo y techo, se cumplen las conclusiones. En efecto, n=1 nunca se fusiona. El [teorema del 16](AlturaVecinas.lean) garantiza algún retorno con x_R≥2n antes de H, pues de otro modo se alcanzaría yⱼ≥16n+10. No hace falta que H sea la primera fusión. Para la versión de retorno sí importa n>1, pues n=1 retorna en dos pasos.

La visita permite aplicar inducción fuerte a n. También la permite un descenso directo si se retira el suelo y éste falla. Así, el menor contraejemplo a Collatz no puede tener un retorno con ambos recorridos bajo ese techo. Para la visita individual se obtiene después el [techo exacto](MARGEN_VISITA.md). La extensión al prefijo por encima de 17n/2 y los pares sin retorno requieren otros argumentos.

[Lean certifica la visita física](VisitaVecinas.lean) en `Franjas.visitaVuelta` y `visita`, la existencia del retorno en `hayRetorno` y [la clase completa](PrefijoVisita.lean) en `completaVuelta` y `completa`. El presupuesto uniforme de cuatro pasos es [óptimo](#por-qué-tres-pasos-no-bastan).

## El retorno por sí solo fuerza la altura óptima

La tabla cerrada de [Franjas](Franjas.lean) no contiene ninguna banda en (1,1), el estado de retorno. Por tanto, una vez en una banda excluida, el cierre `mantiene` impide tanto la fusión como el retorno mientras siga el marco. [RetornoBajo.lean](RetornoBajo.lean) comprueba además que de los pasos 1 a 21 no se puede volver a (1,1) por las ramas restantes. Se recuperan el mismo prefijo y la misma identidad de y₁₆ que para las fusiones.

Incluso sin imponer techo, para n>1 con xⱼ≥n hasta un retorno R, el máximo M de los dos recorridos hasta R satisface **65536 M≥531441 n+2748341**. Si fallase con n≥500, se cumpliría el techo y y₁₆ daría la contradicción. Para 2≤n<500 el núcleo descarta un retorno bajo el límite relajado 2M≤17n+84 antes de perder el suelo. Es `Franjas.alturaVuelta`. La [familia de igualdad en H=88](FRANJAS.md) alcanza la recta ya hasta el primer retorno, por la cota inferior aplicada a ese prefijo y la superior hasta 88. Esta última deducción es escrita.

## Cómo se fuerza la visita

El prefijo da R>21 y n≡1989627 módulo 2²¹. En 1,…,20 se descarta también el retorno por cálculo sobre el representante, pues a pesos iguales ambos sitios se trasladan en la misma cantidad. En 21 se tiene p=14, q=13, 3y=x+4, x≡17 módulo 27 y 1140n≤500x≤1141n.

Desde ahí seguimos la terna (z,c,t). Aquí z=1+p−q, la distancia es c=y−3x si z=0 o c=3^(z−1)y−x en otro caso, y t=x mod 27. Para a=x mod 2, la nueva cifra ternaria es 14(3ᵃt+a) mod 27. Las dos primeras coordenadas y el intervalo para 500x/n siguen las [mismas reglas de Franjas](Encierro.lean).

Cortamos al entrar en (0,11,20). El [generador](control_visita.py) da [86 filas](VisitaDatos.lean) con 120 flechas contando la salida. El núcleo de Lean comprueba las dos transiciones de cada fila. Cada una queda descartada por las franjas, permanece dentro de la tabla o llega a la marca. Las filas anteriores excluyen tanto el retorno como la fusión equilibrada. La marca tiene una sola flecha de entrada, desde (1,7,13) con a=0. El intervalo de llegada es [500,761]. Las etiquetas de distancia arrancan en cero y aumentan a lo sumo en uno por flecha. Llegar a la marca requiere al menos siete pasos desde 21.

Por tanto hay que alcanzarla antes de R. El mínimo 28 se realiza en la [familia de igualdad en 88](FRANJAS.md) con r=253647867. La fecha hallada por otras reglas de visita puede ser anterior.

## Por qué el mismo prefijo basta para todo levantamiento

El suelo y el techo se conocen desde n. Al sustituirlo por r, la altura relativa puede aumentar. Para 0≤j≤i escribimos Xⱼ=Tʲ(r). Las paridades antes de i coinciden y

    Xⱼ / xⱼ ≤ (r+j/3)/n.

En una mitad se conserva la razón. En un paso impar pasa de X/x a (3X+1)/(3x+1), con un aumento a lo sumo 1/(3n) por x≥n. Así, hasta j≤r/5 se tiene Xⱼ≤10r. Además r≥1989627 por el prefijo inicial.

**Ventanas de 18 pasos.** En cada fila w se asigna un código a cada palabra de longitud 18 que sigue dentro de la tabla, empezando por las que toman el cero. El número de palabras de longitud cero es uno por fila. A cada longitud siguiente se suman las cantidades de las hijas interiores. [Dos cálculos](evidencia_visita.txt) y [el núcleo](VentanasVisita.lean) verifican 77317 pares de fila y palabra. El segundo cálculo de Python levanta directamente las dos cifras de los enteros.

Para 21≤j y j+18<i, la fila da Xⱼ mod 27 porque ya hubo al menos 14 entradas impares. Las 18 paridades determinan Xⱼ mod 2¹⁸ por invertibilidad de las potencias de tres. Así el código y el cociente entero de Xⱼ por 27·2¹⁸=7077888 determinan Xⱼ y la terna. Si se repitiesen, la misma sucesión de paridades desde Xⱼ daría la misma sucesión de ternas hasta alcanzar la marca en una fecha anterior a i. Queda excluido por la primera entrada.

Si 5i≥r, tomar j desde 21 hasta ⌊r/5⌋−19 inclusive. La inyectividad obligaría a

    ⌊r/5⌋−39 ≤ 77317 (1+⌊10r/7077888⌋).

La desigualdad falla ya en r=1989627 y en todo valor mayor, como se ve acotando el primer piso por debajo con r/5−1 y el segundo por arriba con 10r/7077888. Se concluye 5i<r. Aplicando la cota de razones en i se obtiene

    X/r < (16/15)(761/500) < 27/16.

Como X≡20 módulo 27, esto da 0<m₀<r. Por 3^pᵢ r≤2ⁱ X también se tiene b<2ⁱ. El levantamiento afín y los cuatro pasos explícitos prueban la fórmula para todo t. No hace falta que el representante r ni los otros levantamientos tengan por sí mismos una fusión bajo techo.

## Por qué tres pasos no bastan

Para cada entero t≥0 tomar

    n = 40563962315142332239667407808052404066081787 + 27·2¹⁴⁵ t.

[Franjas.Cuatro.cuatroNecesarios](CuatroVisita.lean) certifica el marco, el primer retorno R=140 y el primer encuentro equilibrado H=145. Para todo 0≤i<140, 0<m<n y 0≤j≤3 se tiene Tʲ(m)≠xᵢ. Se excluyen incluso los visitantes individuales. El factor 27 en el incremento conserva las congruencias desde el paso cero.

Para comprobar la exclusión basta x≥n y las cuatro filas siguientes. Se obtienen abriendo las ramas inversas x↦2x y x↦(2x−1)/3 cuando ésta es entera. Lean comprueba la suficiencia por los pasos directos de T.

| Si se cumple | Se exige |
|---|---|
| x≡2 módulo 3 | 2x≥3n+1 |
| x≡8 módulo 9 | 4x≥9n+5 |
| x≡4 módulo 9 | 8x≥9n+5 |
| x≡26 módulo 27 | 8x≥27n+19 |

**Plazos mínimos.** La exclusión de R<114 o H<145 para ejemplos que necesitan cuatro pasos usa un [cálculo finito separado](control_cuatro.py). Se inicia en 21 y se ignoran las visitas anteriores. El estado guarda z, c, p, x mod 27 y si ya hubo retorno. Se descartan las franjas z≥5 o c≥29 y las pendientes que exceden el techo en cualquiera de los dos lados. Antes del primer retorno, sea G el máximo de 3ᵃ/2ʲ sobre las inversiones enteras de hasta tres pasos desde x, con a elecciones impares e incluyendo la palabra vacía. Los tres dígitos ternarios bastan para reconocerlas. El origen invertido es positivo y ≤x/G. La ausencia de visita exige x≥Gn. Desde el retorno sólo se exige G=1 por el suelo.

Para cada fecha k hasta 145 el suelo anterior da xₖ/n≤(3^p/2ᵏ)(1+1/(3·1989627))ᵏ. El control `piso` verifica que la mayor pendiente inferior a uno sigue por debajo de uno con esa corrección. Se retira también toda transición con la cota superior estrictamente menor que G. Al reunir estados iguales sólo se conserva información necesaria. Los [primeros plazos que sobreviven](evidencia_cuatro.txt) son 114 para el retorno y 145 para la fusión. El primero se realiza en n=34127930262655062652073585892285435, verificado sobre enteros por inversión exhaustiva. La familia certificada alcanza el segundo. La minimalidad de los plazos usa este cálculo, mientras que la optimalidad del presupuesto de cuatro pasos está certificada íntegramente en Lean.

## Reproducción

Desde esta carpeta con Lean 4.32.2 y Bash, en una carpeta temporal nueva para los productos,

```bash
set -eo pipefail
export LEAN_PATH="$(mktemp -d)"
lean --version
python3 -B control_visita.py --salida "$LEAN_PATH/VisitaDatos.lean" | diff -u evidencia_visita.txt -
diff -u VisitaDatos.lean "$LEAN_PATH/VisitaDatos.lean"
python3 -B control_cuatro.py --hasta 145 | diff -u evidencia_cuatro.txt -
for m in ../raton20261212/Salidas Reinicios AlturaVecinas Franjas Encierro PrefijoVecinas RetornoBajo VisitaDatos VisitaVecinas VentanasVisita PrefijoVisita CuatroVisita
do
    lean -R .. -o "$LEAN_PATH/${m##*/}.olean" "$m.lean"
done
```

Las consultas `#print axioms` de los resultados finales sólo usan propext, Classical.choice y Quot.sound.
