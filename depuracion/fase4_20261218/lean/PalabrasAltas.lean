import SumaBandas
import PalabrasBarrera

/- Se ha consumido el primer impar. En un nodo quedan k pasos y se
   han leído w impares. La raíz de la banda j tiene k=61+j y w=1.
   El mismo árbol sirve para todas las bandas. -/
namespace PalabrasAltas
open Finset Salidas Reinicios Cota PrimeraAfin PanelAfin BandasPrecio
open scoped Classical
variable {m H J B h L r j k t i w : ℕ}

def numero : ℕ → ℕ → ℕ
  | 0,w => if 10000*2^62≤10241*3^w then 1 else 0
  | k+1,w => if 10000*2^62≤10241*3^w*2^(k+1) then
      numero k w + numero k (w+1) else 0

def Sigue (k w x : ℕ) : Prop :=
  ∀ i≤k, 10000*2^62*2^i ≤ 10241*3^(w+peso i x)*2^k

theorem inicio (k w x : ℕ) :
    Sigue (k+1) w x ↔ 10000*2^62≤10241*3^w*2^(k+1) ∧ Sigue k (w+x%2) (T x) := by
  have e (i : ℕ) : w+peso (i+1) x=w+x%2+peso i (T x) := by rw [peso];omega
  constructor
  · intro h
    refine ⟨by simpa [peso] using h 0 (by omega),?_⟩
    intro i hi
    have a := h (i+1) (by omega)
    rw [e,pow_succ 2 i,pow_succ 2 k,←mul_assoc _ (2^k) 2] at a
    omega
  · rintro ⟨h,g⟩ i hi
    cases i with
    | zero => simpa [peso] using h
    | succ i =>
      rw [e,pow_succ 2 i,pow_succ 2 k,←mul_assoc _ (2^k) 2]
      have a := g i (by omega)
      omega

theorem leer (k w a b n : ℕ) (hb : b%2=1) :
    (∑ i∈range (2^k*n), if Sigue k w (a+b*i) then 1 else 0) = numero k w*n := by
  induction k generalizing w a b with
  | zero =>
    simp [numero,Sigue,peso]
  | succ k ih =>
    rw [pow_succ',mul_assoc,Regresos.partir,numero]
    by_cases h : 10000*2^62≤10241*3^w*2^(k+1)
    · rw [ite_eq_left h,add_mul]
      have paso (e : ℕ) :
          (∑ i∈range (2^k*n), if Sigue (k+1) w (a+b*(2*i+e)) then 1 else 0)
          = numero k (w+(a+b*e)%2)*n := by
        let c := 3^((a+b*e)%2)*b
        have hc : c%2=1 := by unfold c;rw [Nat.mul_mod,hb];norm_num [Nat.pow_mod]
        rw [←ih (w+(a+b*e)%2) (T (a+b*e)) c hc]
        apply sum_congr rfl
        intro i _
        obtain ⟨hp,ht⟩ := bit (a+b*e) 0 (b*i)
        simp only [pow_zero,one_mul] at hp ht
        have hs : a+b*(2*i+e)=a+b*e+2*(b*i) := by ring
        unfold c
        rw [hs,inicio,hp,ht,←mul_assoc (3^_)]
        simp only [h,true_and]
      rw [paso 0,paso 1]
      simp only [mul_zero,add_zero,mul_one]
      rcases show a%2=0 ∨ a%2=1 by omega with he|he
      · rw [he,show (a+b)%2=1 by omega,add_zero]
      · rw [he,show (a+b)%2=0 by omega,add_zero,add_comm]
    · simp only [inicio,h,false_and,ite_false,sum_const_zero,add_zero,zero_mul]

theorem impar (k a n : ℕ) :
    (∑ i∈range (2^k*n), if Sigue k 1 (T (2*(a+i)+1)) then 1 else 0) =
    numero k 1*n := by
  rw [←leer k 1 (3*a+2) 3 n rfl]
  apply sum_congr rfl
  intro i _
  rw [show T (2*(a+i)+1)=3*a+2+3*i by rw [T,ite_eq_right (by omega)]; omega]

theorem prefijo (p : Inicial L r) (hi : i≤L) : Inicial i r := by
  intro a ha e
  apply p (a+(L-i)) (by omega)
  rw [Salidas.sumar,e,←Salidas.sumar,show i+(L-i)=L by omega]

theorem vive (alt : Altos) (hm : 2^71≤m) (no : ¬ Menor m H J)
    (hb : 78≤B) (hj : j≤16) (hr : r%2=1) (u : r<2^j*m)
    (q : Marca m B H J r t) : Sigue (61+j) 1 (T r) := by
  obtain ⟨h,hh,L,p,_⟩ := q
  have v : 78≤L := by
    have u := p.2.2.2.2
    have a := tope L r
    omega
  have c (a : ℕ) (ha : a≤L) : m ≤ iterar a r := by
    by_contra! b
    exact no ⟨iterar a r,BasesPadres.positivo a r (by omega),b,h,hh,L-a,
      (Nat.sub_le _ _).trans p.2.1,
      by rw [←Salidas.sumar,show a+(L-a)=L by omega]; exact p.2.2.2.1⟩
  intro i hi
  have hi' : i+1≤L := by omega
  have e := alt _ _ (prefijo p.2.2.1 hi') (fun a ha => hm.trans (c _ (by omega)))
  have z := ((Nat.mul_le_mul_left _ (c _ hi')).trans e).trans
    (Nat.mul_le_mul_left _ u.le)
  rw [show peso (i+1) r=1+peso i (T r) by rw [peso,hr]] at z
  have t : 10000*2^(i+1) ≤ 10241*3^(1+peso i (T r))*2^j := by
    apply Nat.le_of_mul_le_mul_right _ (show 0<m by omega)
    rw [mul_assoc _ (2^j) m]
    exact z
  rw [pow_succ] at t
  rw [pow_add 2 61 j]
  linarith only [Nat.mul_le_mul_left (2^61) t]

end PalabrasAltas
#print axioms PalabrasAltas.impar
#print axioms PalabrasAltas.vive
