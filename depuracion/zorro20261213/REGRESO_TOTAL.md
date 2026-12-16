# Ratón, Leonas, Cigarras y Vicuñas · Todos los primeros regresos

16 de diciembre de 2026 · C79, B70 y A69 · [Biyectividad restringida](BIYECCION_RETORNO.md) · [Orden de los antecedentes](ORDEN_REGRESO.md) · [Evidencia](evidencia_regreso_total.txt)

La [inversa de los lados derechos](ANTECEDENTES_Y.md) restringe la lista a yₖ. Las [seis clases binarias](SEIS_CLASES_Y.md) deciden desde k cuándo se regresa a otro lado derecho.

## Retorno sin restricción de índice

Sea T(a)=a/2 en pares positivos y (3a+1)/2 en impares positivos, continuando tras 1. **Para todo l≥0 hay una primera fecha positiva t con Tᵗ(9l+2)=9j+2. Cada j≥0 tiene exactamente 3+2ν₃(4j+1) antecedentes l.** El regreso se mide al conjunto de los números congruentes con 2 módulo 9. Por ejemplo, para j=0 los orígenes son x₀=2, x₂=20 y x₁₄=128, con fechas 2, 5 y 6. Que todo índice tenga un siguiente regreso no demuestra la llegada a 1.

## Construcción directa

Desde xₗ dividir por cuatro hasta dos veces, sólo mientras sea divisible por cuatro. Llamar p al número de divisiones y a al resultado. Así xₗ=4ᵖa, con p=0,1,2. Tras una división el resto módulo 9 es 5 y tras dos es 8. Los pasos intermedios tampoco dan 2. Se tiene a≡2 módulo 3 y se cumple 4∤a o a≡8 módulo 9.

Escribir a+1=2ʳu con u impar y F=3ʳu. Tomar b=0 si F≡1 módulo 4 y b=1 si F≡3 módulo 4. Después de r pasos impares y dos pasos más se llega a z con 4z+1=3ᵇF. Este último es múltiplo de nueve. En efecto, 3 divide a u. Si r=b=0, se cumple 4∣a y por tanto a≡8 módulo 9. Se obtiene

    4z+1=36j+9,    z=xⱼ,    t=2p+r+2.

En los pasos 1 a r desde a, al valor más uno lo divide 9. En el paso r+1 el doble del valor más uno es múltiplo de 3. Así no hay otro regreso anterior. [TramoGeneral](TramoGeneral.lean) y [RegresoTotal](RegresoTotal.lean) prueban la existencia y la primera fecha incluso con r=0.

La [escala por destino](ESCALA_TOTAL.md) compara todas las etiquetas de dos orígenes de esta lista.

## Lista inversa exacta

Fijar j, e=ν₃(4j+1) y v=(4j+1)/3ᵉ. Para b=0,1 tomar todos los enteros r≥0 con r+b≤e+1. Calcular

    u = (36j+9)/3^(r+b),    a = 2ʳu−1.

El entero u es impar y múltiplo de 3. Según a sea 2, 5 u 8 módulo 9, tomar respectivamente p=0, 1 o 2. Devolver l=(4ᵖa−2)/9 y t=2p+r+2. Las condiciones anteriores prueban que cada par da un primer regreso válido. En dirección inversa todo regreso da uno de esos pares, pues 3 divide a u y la valoración de 36j+9 es e+2.

No puede haber dos pares para l. Las fechas coincidirían por ser primeras. Si se quitasen más pares de divisiones en una presentación, en la que quita menos quedaría a divisible por cuatro, luego r=0. Las fechas ya no podrían ser iguales. Al coincidir p y t también coinciden r, u y b. [FibraRegreso](FibraRegreso.lean) verifica los dos sentidos de la unicidad.

Los números 2r+b recorren 0…2e+2 una vez cada uno. [CuentaRegreso.cuenta](CuentaRegreso.lean) construye una enumeración inyectiva y exhaustiva por ese intervalo. Para yₘ=x₉ₘ₊₂, la cantidad es 7+2ν₃(4m+1). La [verificación independiente](PLAZOS_EXTERIORES.md#reproducción) comprueba tanto la lista inversa como el primer regreso directo.
