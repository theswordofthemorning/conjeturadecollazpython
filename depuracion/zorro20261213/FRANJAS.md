# Gatas y Leonas · Altura óptima con retornos

14 de diciembre de 2026 · [Altura inicial](ALTURA_VECINAS.md) · [Últimas 22 entradas y visitas](FINAL_VECINAS.md) · [La misma altura hasta el retorno](VISITA_CUATRO.md#el-retorno-por-sí-solo-fuerza-la-altura-óptima)

En los positivos, T divide por dos al par y lleva al impar a (3x+1)/2. Se continúa tras 1. Para n≥1 usamos xᵢ=Tⁱ(n), yᵢ=Tⁱ(n+1) y contamos pᵢ,qᵢ entradas impares respectivas en 0,…,i−1. Hay fusión equilibrada en H si x_H=y_H y p_H=q_H. Pedimos xᵢ≥n para 0≤i≤H. Sea M el máximo de ambos recorridos en ese intervalo.

**Teorema en Lean.** Incluso permitiendo retornos a vecinos con pesos iguales,

    65536 M ≥ 531441 n + 2748341.

[Franjas.optimo](PrefijoVecinas.lean) prueba la cota para todo H. [Franjas.recta](IgualdadPico.lean) da igualdad en H=88 para cada n=70170707239390476756737019+2^88 t, t≥0. El pico es y₁₆. Por tanto el ínfimo de M/n es 531441/65536 ≈ 8,109146 y la ordenada también es óptima a esa pendiente. El ínfimo del cociente no se alcanza. [Sin retorno previo](TERNAS.md) el coeficiente sube a 16.

## Por qué las alturas determinan las cifras

Bajo el techo adicional 2M≤17n, [Franjas.residuo](PrefijoVecinas.lean) fuerza H≥21, n≡1989627 módulo 2²¹ y 65536 y₁₆=531441 n+2748341. Así se obtiene la cota general por contradicción. Para n≥500 una violación implicaría el techo. En 2≤n<500 el núcleo comprueba en hasta 23 pasos que se rompe el suelo o se supera incluso 17n/2+42 antes de reunirse. Para n=1 los recorridos alternan 1 y 2 en oposición.

1. En cada paso guardamos z=1+p−q y c=y−3x si z=0, o c=3^(z−1)y−x si z≥1. Partimos de (1,1). La entrada izquierda a=x mod 2 fija b=(a+c) mod 2 y z'=z+a−b. El paso que llevaría de z=0 a −1 exigiría un derecho ≥9n. Las [ecuaciones de transición](Encierro.lean) siguen la distancia hasta la fusión (1,0).
2. Para n≥500 encerramos 500x/n en intervalos enteros [l,r]. Por 2x'=3^a x+a basta pasar a [⌊3^a l/2⌋,⌈(3^a r+a)/2⌉] y recortar a [500,4250], o a [500,1417] si z'=0. Mantener franjas separadas en un mismo estado permite descartar caminos que una sola envolvente conservaría.
3. [El generador](control_franjas.py) propone [130 franjas en 118 estados](Franjas.lean). Incluye además todas las alturas permitidas si c>0 y se cumple z≥5 o c≥29. En Lean, `cerradas` comprueba las filas finitas, `cola` trata la parte ilimitada e `imposible` prueba que entrar impide la fusión a cualquier plazo mientras se conserve el marco.
4. Desde el origen, [los prefijos restantes](evidencia_franjas.txt) se reducen a uno entre los pasos 16 y 21. Las 21 entradas izquierdas son `110110110101101101011`. Las paridades fijan el resto porque 3¹⁴ es invertible módulo 2²¹. Ya a 16 pasos n≡23547 módulo 65536, de donde sale la expresión de y₁₆.

En [Ratón](QUINCE_MENOS.md) ese prefijo binario aún tiene cinco restos pendientes módulo 589824, a saber 23547, 89083, 220155, 416763 y 482299. La condición de fusión bajo techo sólo selecciona parte del prefijo. El argumento no garantiza una reunión para vecinos arbitrarios.

## Reproducción

Desde esta carpeta, con Lean 4.32.2, en Bash y con una carpeta temporal nueva,

```bash
export LEAN_PATH="$(mktemp -d)"
for m in ../raton20261212/Salidas Reinicios AlturaVecinas Franjas Encierro PrefijoVecinas IgualdadPico FinalDatos UltimasVecinas
do
    lean -R .. -o "$LEAN_PATH/${m##*/}.olean" "$m.lean" || break
done
python3 -B verificar_variaciones.py
```

Las consultas de axiomas sólo requieren propext, Classical.choice y Quot.sound. El control de Python regenera las tablas y los conteos en archivos temporales y los compara con las fuentes versionadas.
