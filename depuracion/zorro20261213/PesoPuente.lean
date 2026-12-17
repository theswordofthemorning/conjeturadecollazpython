/- Presupuestos de impares en los dos sentidos de una cadena. -/
import PuenteDesfase
namespace PesoPuente
open Salidas TresUnos PuenteDesfase

theorem suma (i j x : Nat) :
    peso (i+j) x = peso i x + peso j (iterar i x) := by
  induction i generalizing x with
  | zero => simp [peso,iterar]
  | succ i ih =>
    rw [Nat.succ_add,peso,peso,iterar,ih]
    omega

theorem mono {p q x : Nat} (h : p≤q) : peso p x ≤ peso q x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact (tramo p k x).1

theorem trasladarPeso {x i y j : Nat} (a : iterar i x = iterar j y) (n : Nat) :
    peso (i+n) x + peso j y = peso (j+n) y + peso i x := by
  rw [suma,suma,a]
  omega

-- Control del tamaño de una fibra. Se generaliza el suelo de SeparacionDoble.
theorem pasoImpar {m p z : Nat} (h : m≤z) :
    (3*m-(p+1))*(3*z+1) ≤ 3*((3*m-p)*z) := by
  by_cases b : p≥3*m
  · rw [show 3*m-(p+1)=0 by omega]; omega
  rw [show 3*m-p=(3*m-(p+1))+1 by omega,Nat.add_mul,Nat.one_mul,
      Nat.mul_add,Nat.mul_one,Nat.mul_left_comm _ 3 z]
  omega

theorem fibra {m a j : Nat} (e : ∀ i, i≤j → m≤iterar i a) :
    2^j*((3*m-peso j a)*iterar j a) ≤ 3*m*(3^(peso j a)*a) := by
  induction j with
  | zero => simp [peso,iterar]
  | succ j ih =>
    have t := ih (fun i l => e i (by omega))
    have u := e j (by omega)
    rw [suma j 1,sumar j 1,Nat.pow_succ',Nat.mul_assoc 2,Nat.mul_left_comm 2]
    generalize peso j a = p at *
    generalize iterar j a = z at *
    rw [show peso 1 z=z%2 by simp [peso],show iterar 1 z=T z by rfl]
    by_cases o : z%2=0
    · rw [o,Nat.add_zero,Nat.mul_left_comm 2,show 2*T z=z by unfold T; split <;> omega]
      exact t
    rw [show z%2=1 by omega,Nat.mul_left_comm 2,show 2*T z=3*z+1 by unfold T; split <;> omega,
        Nat.pow_succ',Nat.mul_assoc 3 (3^p) a,Nat.mul_left_comm (3*m) 3]
    have w := Nat.mul_le_mul_left (2^j) (pasoImpar (p:=p) u)
    rw [Nat.mul_left_comm (2^j) 3] at w
    omega

theorem producto (n x : Nat) : 3^(peso n x)*x ≤ 2^n*iterar n x := by
  induction n generalizing x with
  | zero => simp [peso,iterar]
  | succ n ih =>
    have a : 3^(x%2)*x ≤ 2*T x := by
      unfold T
      split
      · rename_i h; rw [h]; simp; omega
      · rw [show x%2=1 by omega]; simp; omega
    rw [peso,Nat.pow_add,Nat.mul_assoc,iterar,Nat.pow_succ',Nat.mul_assoc]
    have p := Nat.mul_le_mul_left (3^peso n (T x)) a
    rw [Nat.mul_left_comm _ 2] at p
    exact Nat.le_trans p (Nat.mul_le_mul_left _ (ih (T x)))

-- f y b cuentan sólo los impares de los tramos internos. u y v son tiempos.
inductive Ruta : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | enlace {x i y j} (e : iterar i x = iterar j y) : Ruta x i y j 0 0 0 0
  | agregar {x i z l r y j f b u v} (e : iterar i x = iterar l z)
      (c : Ruta z r y j f b u v) :
      Ruta x i y j (f+(peso r z-peso l z)) (b+(peso l z-peso r z))
        (r+u-l) (v+(l-(r+u)))

theorem cobro {x i y j f b u v : Nat} (c : Ruta x i y j f b u v) :
    iterar (i+u) x = iterar (j+v) y ∧
    peso (i+u) x ≤ peso i x + f ∧ peso (j+v) y ≤ peso j y + b ∧
    peso (i+u) x + peso j y + b = peso (j+v) y + peso i x + f := by
  induction c with
  | enlace e => exact ⟨e, by simp only [Nat.add_zero]; omega⟩
  | @agregar x i z l r y j f b u v e _ ih =>
    obtain ⟨w,p,q,a⟩ := ih
    have m := trasladarPeso e (r+u-l)
    have n := trasladarPeso w (l-(r+u))
    rw [show l+(r+u-l)=r+u+(l-(r+u)) by omega] at m
    rw [Nat.add_assoc j v] at n
    have d := mono (x:=z) (show r≤r+u by omega)
    refine ⟨unir e w, ?_⟩
    by_cases h : l≤r+u
    · rw [show l-(r+u)=0 by omega] at m n ⊢
      simp only [Nat.add_zero] at m n ⊢
      omega
    · rw [show r+u+(l-(r+u))=l by omega] at m n
      omega

-- La diferencia de pesos de una coincidencia síncrona no cambia al prolongarla.
theorem conservar {x y P Q k n a b : Nat}
    (t : k≤n) (e : iterar (P+k) x = iterar (Q+k) y)
    (w : a+peso (P+k) x=b+peso (Q+k) y) :
    a+peso (P+n) x=b+peso (Q+n) y := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le t
  have u := trasladarPeso e d
  rw [Nat.add_assoc P,Nat.add_assoc Q] at u
  omega

theorem margen {a b p q x y h n : Nat}
    (j : 10000*(b+q)+1170*h < 10000*(a+p))
    (l : 205*h < 10000*x) (r : 10000*y+375*h < 10000*n)
    (k : 10000*n ≤ 1750*h) : b+q+y < a+p+x := by omega

theorem constantes :
    960225*455 < 437*1000000 ∧
    2^912 * 205^205 * 1545^1545 > 1750^1750 ∧
    2^1312 * 375^375 * 1375^1375 > 1750^1750 ∧
    415*790 > (84+240)*1000 ∧ 415*790 > (44+280)*1000 ∧
    (999-175-1)*10 > 585*12 ∧ ((795-575)*10000 + 1584*1375)*415 > 1815*1000000 ∧
    1000+585*(1200-240)<575000 := by decide +kernel

-- Sólo se pide la implicación de B243 en el encuentro prolongado.
def Coste (x y P Q h : Nat) : Prop :=
  ∀ i j, iterar i x=iterar j y →
    10*(peso i x-peso P x) ≤ 12*h → 10*(peso j y-peso Q y) ≤ 12*h →
    205*h < 10000*(peso i x-peso P x) ∧ 1375*h < 10000*(peso j y-peso Q y)

theorem exigencia {x i y j f b u v P Q h : Nat}
    (ruta : Ruta x i y j f b u v) (ley : Coste x y P Q h)
    (p : i≤P) (q : j≤Q) (a : 10*f≤12*h) (c : 10*b≤12*h) :
    205*h < 10000*f ∧ 1375*h < 10000*b := by
  obtain ⟨eq,iz,der,_⟩ := cobro ruta
  have l := mono (x:=x) p
  have r := mono (x:=y) q
  have w := ley _ _ eq (by omega) (by omega)
  omega

-- Once tramos de presupuesto r+1 no bastan. El umbral sólo concierne al
-- redondeo de r, bajo las hipótesis anteriores sobre el coste.
theorem doce {h f b positivos negativos : Nat}
    (grande : 100000≤h)
    (a : 205*h < 10000*f) (c : 1375*h < 10000*b)
    (p : f ≤ positivos * (3*(h+5)/200 + 2))
    (q : b ≤ negativos * (3*(h+5)/200 + 2)) :
    2≤positivos ∧ 10≤negativos ∧ 12≤positivos+negativos := by
  have m : 2≤positivos := by
    by_cases g : positivos≤1
    · have := Nat.mul_le_mul_right (3*(h+5)/200 + 2) g
      omega
    omega
  have n : 10≤negativos := by
    by_cases g : negativos≤9
    · have := Nat.mul_le_mul_right (3*(h+5)/200 + 2) g
      omega
    omega
  omega

-- P y Q limitan los contactos exteriores. Cada aparición intermedia
-- aporta a un sentido a lo sumo r+1 y al otro cero.
theorem sinOnce {x i y j f b u v P Q h pos neg : Nat}
    (grande : 100000≤h)
    (ruta : Ruta x i y j f b u v) (ley : Coste x y P Q h)
    (p : i≤P) (q : j≤Q)
    (a : f≤pos*(3*(h+5)/200+2)) (c : b≤neg*(3*(h+5)/200+2))
    (once : pos+neg≤11) : False := by
  have l := Nat.mul_le_mul_right (3*(h+5)/200+2) (show pos≤11 by omega)
  have r := Nat.mul_le_mul_right (3*(h+5)/200+2) (show neg≤11 by omega)
  obtain ⟨m,n⟩ := exigencia ruta ley p q (by omega) (by omega)
  have := doce grande m n a c
  omega

-- La igualdad temprana sincronizada mantendría el empate en N.
theorem sinEncuentro {x y P Q a b n h : Nat}
    (j : 10000*(b+peso Q y)+1170*h < 10000*(a+peso P x))
    (l : 205*h < 10000*peso n (iterar P x))
    (r : 10000*peso n (iterar Q y)+375*h < 10000*n)
    (k : 10000*n ≤ 1750*h)
    (ley : ∀ i t, i≤P+n → t≤Q+n → iterar i x=iterar t y →
       i+Q=t+P ∧ a+peso i x=b+peso t y) :
    ∀ i t, i≤P+n → t≤Q+n → iterar i x≠iterar t y := by
  intro i t u v e
  obtain ⟨g,w⟩ := ley i t u v e
  have m := margen j l r k
  have z := trasladarPeso e (P+n-i)
  rw [show i+(P+n-i)=P+n by omega,show t+(P+n-i)=Q+n by omega,suma P n,suma Q n] at z
  omega

#print axioms sinOnce
#print axioms sinEncuentro
#print axioms pasoImpar
#print axioms fibra
#print axioms producto
#print axioms exigencia
#print axioms doce
#print axioms suma
#print axioms mono
#print axioms trasladarPeso
#print axioms cobro
#print axioms conservar
#print axioms margen
#print axioms constantes
end PesoPuente
