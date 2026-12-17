# Ratón, Leonas, Cigarras y Vicuñas · La fecha final de un prefijo finito

16 de diciembre de 2026 · C132, B123 y A122 · [PrefijoExacto](PrefijoExacto.lean) · [PuntoFinal](PuntoFinal.lean) · [Evidencia](evidencia_ventana_exacta.txt)

Para x>0 y H≥0 escribimos S(H,x) para la unión de S(Tⁱx) entre i=0 y H. Se usan T y [λ](PLAZO_HOJAS.md) con D=H+λ(Tᴴx). Vale para toda fuente n

    sₙ ∈ S(H,x)  ⇔  Tʲx = 27n+20 para algún 2 ≤ j ≤ D+2.

Por la [ventana local](VENTANA_EXACTA.md), las fechas de previas que aporta la posición i forman el intervalo de búsqueda [i,i+λ(Tⁱx)]. La unión cubre [0,D] porque los inicios son consecutivos y los finales no retroceden. Se traslada por dos. La pertenencia es existencial y no exige que j sea la última visita.

## La etiqueta excepcional

El [selector final](SELECTOR_FINAL.md) aplicado a Tᴴx da 1 exactamente cuando 1 está en S(H,x). Con su valor y el de Tᴰx hay sólo dos casos.

* Si el selector da 1, el valor ordinario es 1 o 5.
* Si da sₙ, el valor ordinario es previa de n.

Se prueba por inducción sobre el argumento del selector. P y D coinciden con uno y dos pasos. La racha final conserva F y llega a una previa. Una vertical traslada previas y conserva el conjunto {1,5} en el extremo que viene del hijo. En esta última afirmación se usa T³(2b+1)=T²b para b≡2 módulo 4, analizando aparte las primeras fechas. El caso b=1 obliga a incluir 5. Por ejemplo, x=3 y H=0 dan D=1 y Tᴰx=5 con hoja 1.

## Alcance

Queda resuelto el problema de reconstruir el prefijo aunque haya repeticiones. La [medida anterior](LECTURA_CORTE.md) que pregunta si una misma etiqueta **vuelve alguna vez** después de H+2 sigue necesitando distinguir recurrencia. La nueva prueba conserva cada fecha dentro del intervalo. No afirma unicidad de ocurrencia fuera de él.
