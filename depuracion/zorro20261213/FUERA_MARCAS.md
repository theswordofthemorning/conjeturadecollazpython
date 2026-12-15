# Tritonas · Una salida fuera de S y dos relojes independientes

14 de diciembre de 2026 · [Tres marcas](TRES_MARCAS.md) · [Recorrido](RECORRIDO.md) · [Lean](FueraMarcas.lean) · [Cálculo](control_fuera.py) · [Evidencia](evidencia_fuera.txt)

**A los 14 pasos aparece por primera vez un intercambio cuya salida par puede quedar fuera de S sin la fusión de dos pasos.** El primer ejemplo de esa fila es x=175100 con salida y=70120. En subclases de la misma fila, después del intercambio se puede excluir durante tanto tiempo como se quiera cualquier nueva pareja de forma (z,3z+2) en cualquier orden y toda reunión, aun adelantando los caminos con relojes independientes.

## La primera salida

En enteros positivos usamos T(n)=n/2 para n par y T(n)=(3n+1)/2 para n impar. Se sigue después de 1. P(x) pide que los caminos de x y 3x+2 compartan algún valor. Sobre S, los x≡8 módulo 12, se detecta el primer intercambio con el mismo reloj y pesos iniciales 0,1 por el factor tres. Se detiene la búsqueda en la primera fusión equilibrada o reaparición de la forma afín con los pesos correspondientes en cualquier orden, como en [Tres marcas](TRES_MARCAS.md#mapa-y-primera-pérdida).

Hasta 12 pasos hay 30 clases de intercambio. El [control](control_fuera.py) cuenta 22 más a los 13 y 43 a los 14. En todas salvo una se tiene 3∣y+1 al salir a (3y+2,y). La condición vale en la clase entera porque al levantar x dentro de S el salto de y es múltiplo de tres. Al adelantar y por los impares hasta el argumento par v se conserva el factor tres en v+1. Así v pertenece a S o es 2 módulo cuatro, en cuyo caso hay [fusión en dos pasos](INTERCAMBIOS.md). La pérdida de una marca particular puede ocurrir antes.

La única excepción tiene x=11260+16384t e y=4510+6561t. En S, t=1+3u, con u≥0. [FueraMarcas.fila](FueraMarcas.lean) da

    x=27644+49152u,    y=11071+19683u,
    T¹⁴(x)=3y+2,    T¹⁴(3x+2)=y,    P(x) ⇔ P(y).

Siempre y≡1 módulo 3. Si y es impar, avanzar hasta v introduce el factor tres en v+1. Si y≡2 módulo cuatro hay fusión directa. Queda exactamente u≡3 módulo cuatro, con y=v≡4 módulo 12. Esta parte pesa 1/16384 en S, por densidad natural. Dentro de la fila y es uniforme módulo cualquier potencia de dos porque 19683 es impar. Para h≥2 la condición 2ʰ∣y pesa exactamente 2^(−12−h) en S y basta para el resultado siguiente.

## Sin plazo uniforme

Llamemos F(a,b) a la disyunción a=b, a=3b+2 o b=3a+2. No hay condición de pesos en F. Si y≡1 módulo 3 y 2ʰ∣y, [FueraMarcas.sinReunion](FueraMarcas.lean) demuestra que

    0≤i,j≤h,   i+j>0   ⇒   ¬F(Tⁱ(y), Tʲ(3y+2)).

La fecha (0,0) ya tiene la forma inicial. [FueraMarcas.arbitrario](FueraMarcas.lean) elige x en la fila anterior por encima de cualquier cota y para cualquier h. La elección levanta una cifra binaria de u en cada paso.

**Prueba.** Poner t=y/2ʲ. Entonces Tʲ(3y+2)=ct+b, con c=3^(1+⌊j/2⌋) y b=2 si j es par, 1 si es impar. Basta aplicar la regla de T a la constante 2 alternando con 1. Si b=2 se tiene t≡1 módulo 3 y si b=1 se tiene t≡2. Para i≥j el izquierdo es ≤t. En j=0 es estrictamente menor por i>0. En j=1 el derecho vale 3t+1, que queda entre dos candidatos consecutivos de la forma 3z+2. Desde j=2 el coeficiente c es al menos nueve. Esto excluye F.

Para i<j el izquierdo vale 2ᵈt con d=j−i>0.

- La igualdad exige t∣b. Si b=1 se contradice el resto de t. Si b=2 sólo queda t=1 y entonces c+2 es impar.
- Si el derecho es tres veces el izquierdo más dos, b=1 es imposible módulo tres. Con b=2 se tendría c=3·2ᵈ, imposible porque j≥2 es par y 9∣c.
- Si el izquierdo es tres veces el derecho más dos, t∣3b+2. Con b=2 sólo quedan t=1,4 por el resto módulo tres y 3c+8/t es impar. Con b=1 queda t=5 y 2ᵈ=3c+1≥10. Esto falla módulo ocho, pues c≡1 o 3 módulo ocho.

### Una familia con un reloj sin límite

Para h=10242+13122k con k≥0, se cumple 2ʰ≡11071 módulo 19683. Se comprueban el primer exponente y 2¹³¹²²≡1. Elegir u=(2ʰ−11071)/19683 da y=2ʰ. Cuando el reloj del camino iniciado en y supera h, sus valores 1 y 2 ya ocurrieron en h y h−1. Por tanto la exclusión vale **para cualquier i≥0** mientras j≤h e i+j>0. Esto es [FueraMarcas.familia](FueraMarcas.lean). La afirmación se refiere al plazo de la búsqueda. No se excluye una reunión posterior.

## Incluyendo los catorce pasos iniciales

Para la fila física y 2ʰ∣y, las únicas parejas 0≤i,j≤14+h que cumplen F(Tⁱ(x),Tʲ(3x+2)) son **(0,0) y (14,14)**. Cuando ambos relojes han alcanzado 14 se aplica el teorema anterior con los papeles intercambiados.

Para los casos restantes se usa una comprobación escrita y finita. Antes de 14 los dos sitios son afines en y por la fórmula de la fila. Las pendientes son al menos 4096/6561 y las constantes al menos −5. A s pasos del intercambio, para 0≤s≤h, las dos fórmulas son y/2ˢ y 3^(1+⌊s/2⌋)y/2ˢ+2−(s mod 2). Si s≥22, ambas son a lo sumo 3(3/4)¹¹y+2. Para y≥11071, el sitio anterior a 14 es mayor que tres veces cualquiera de ellos más dos.

Quedan pares con al menos un reloj anterior a 14 y el otro hasta 35. [El control](evidencia_fuera.txt) verifica 2436 ecuaciones afines sobre racionales. Una sola es identidad y corresponde al inicio. La mayor raíz aislada es 409600/6487<11071. Se comprueban también los dos recorridos físicos para un representante de cada h de 0 a 64. Las ecuaciones afines y la cota geométrica justifican el enunciado sin límite de h.

## Comprobación y alcance

Después de [compilar Intercambios](TRES_MARCAS.md#evidencia-y-límite), en esta carpeta y con el mismo `LEAN_PATH`,

```bash
set -eo pipefail
lean -R .. -o "$LEAN_PATH/FueraMarcas.olean" FueraMarcas.lean
python3 -B control_fuera.py --hasta 64 | diff -u evidencia_fuera.txt -
```

Lean 4.32.2 usa sólo propext, Classical.choice y Quot.sound en las consultas finales. La primera fecha de salida, la densidad y los cruces que incluyen tiempos anteriores a 14 se justifican fuera de Lean. La obstrucción impide resolver toda esta fila con un plazo común para las dos pruebas indicadas. El [descenso desde el origen](DESCENSO_MARCAS.md#la-fila-sin-fusión-a-plazo-uniforme) permite eliminar preguntas incluso en esta rama.
