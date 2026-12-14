/- Elegir cualquier índice anterior. Una marca ya vista da descenso sin más tests. -/
import ClaseDoce
namespace Extensiones
open Salidas TresUnos Copa SieteRelojes PlazoRama PodaM PruebaM FrecuenciaRama

def marca (m j : Nat) := (iterar m (U j), 2*j+peso m (U j))
def Nueva (n : Nat) := ∀ i, 0<i → i<n → marca n i≠marca n n

theorem posicion {n : Nat} (hn : 0<n) :
    iterar (2*n-1+3) (M (2*n-1))=U n := by
  rw [show 2*n-1+3=2*n-1+2+1 by omega,sumar _ 1,sumar,cima,a_rama hn,doble]
  simp [iterar,T]

theorem todos : Mersenne ↔ ∀ n, 0<n → Llega (U n) := by
  constructor
  · intro h n hn
    rw [←posicion hn,avanza]
    exact h _ (by omega)
  intro h b hb
  have ht := h ((b+1)/2) (by omega)
  rw [←posicion (by omega : 0<(b+1)/2),avanza] at ht
  by_cases ho : b%2=1
  · rwa [show 2*((b+1)/2)-1=b by omega] at ht
  have hg := impares_solo ((b-2)/2)
  rw [show 2*((b-2)/2)+1=2*((b+1)/2)-1 by omega,show 2*((b-2)/2)+2=b by omega] at hg
  exact (mismo_fin hg).mp ht

theorem marcas {i n : Nat} (hi : i≤n) (m : Nat) :
    marca m i=marca m n ↔ Apto m 0 (2*(n-i)) (U i) (U n) := by
  simp only [marca,Prod.mk.injEq,Apto]
  exact and_congr_right fun _ => by omega

def repetidas (i n h : Nat) :=
  (List.range (2^h)).countP (fun j =>
    decide (marca (h+h) (indice i h j)=marca (h+h) (indice n h j)))

theorem recuento {i n : Nat} (hi : i≤n) (h : Nat) :
    repetidas i n h=tras h h 0 (2*(n-i)) (U i) (U n) := by
  unfold repetidas tras cuenta
  conv => rhs; rw [← (orden_libre i h).countP_eq,List.countP_map]
  apply List.countP_congr
  intro j _
  have hh : indice i h j≤indice n h j := by unfold indice; omega
  have he : libre n h j=3^(2*(n-i))*libre i h j := by
    unfold libre
    rw [Nat.pow_mul,←Nat.mul_assoc,←Nat.pow_add,Nat.sub_add_cancel hi]
  rw [decide_eq_true_eq,marcas hh,show indice n h j-indice i h j=n-i by unfold indice; omega,
    subir,subir,he,Function.comp_apply,mismos_bits (t:=libre i h j%2^h) _ _ _ _ (Nat.mod_mod _ _),
    ←prefijo,Nat.pow_zero,Nat.one_mul]

theorem reales {i n h : Nat} (hi : i≤n) (hh : 1≤h) (j : Nat) :
    marca (h+h) (indice i h j)=marca (h+h) (indice n h j) ↔
      Cita (h+h+1) (destino 0 (indice i h j)) (destino 0 (indice n h j)) := by
  let a := indice i h j
  let b := indice n h j
  have ht : a≤b := by unfold a b indice; omega
  have hu : h+h+3≤2*a := by
    have hz := Nat.lt_two_pow_self (n:=h+h)
    unfold a indice
    rw [Nat.mul_add (2^h),←Nat.pow_add]
    omega
  rw [marcas ht]
  change Apto (h+h) 0 (2*(b-a)) (U a) (U b) ↔ Cita _ (destino 0 a) (destino 0 b)
  have he : destino 0 b=destino (destino 0 a) (b-a) := by
    rw [CotaRama.concatenar,Nat.add_sub_of_le ht]
  conv => rhs; rw [he,fisica (grande hu),Exito,←he,doble,doble]
  simp [Apto,iterar,peso,T]

theorem por_anteriores : Mersenne ↔
    ∀ n, 2≤n → Nueva n → ∃ i, 0<i ∧ i<n ∧
      ∀ a, ∃ r, a≤r ∧ 2^(127*r)<repetidas i n (128*r) := by
  rw [todos]
  constructor
  · intro h n hn _
    refine ⟨1,by decide,by omega,fun a => ?_⟩
    obtain ⟨r,hr,he⟩ := abundancia (h 1 (by decide)) (h n (by omega)) 0 (2*(n-1)) a
    exact ⟨r,hr,by rwa [recuento (by omega : 1≤n)]⟩
  intro h n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h1 : n=1
    · exact ⟨0,by rw [h1]; decide⟩
    by_cases hnueva : Nueva n
    · obtain ⟨i,hi,hl,ht⟩ := h n (by omega) hnueva
      have hm : Muchos 0 (2*(n-i)) (U i) (U n) := by
        intro a
        obtain ⟨r,hr,he⟩ := ht a
        exact ⟨r,hr,by rwa [recuento (by omega : i≤n)] at he⟩
      have hp : 0<U n := by
        have := Nat.pow_le_pow_right (by decide : 0<9) hn
        have := nueve n
        omega
      exact transferir (ih i hl hi) hp (volver (b:=0) hm).ida
    apply Classical.byContradiction
    intro hf
    apply hnueva
    intro i hi hl he
    have hj : Junta (U i) (U n) := ⟨n,n,((marcas (by omega : i≤n) n).mp he).1⟩
    exact hf ((mismo_fin hj).mp (ih i hl hi))

theorem quitar_doce {v : Nat} (hv : 0<v) : ¬ Nueva (19+2^143*v) := by
  let n := 12+2^143*v
  intro hn
  have hh : 143≤n+7 := by
    have := Nat.le_mul_of_pos_right (2^143) hv
    unfold n
    omega
  have ht := conservacion (ExponenteDoce.descenso v) (n+7-143)
  rw [Nat.add_sub_of_le hh] at ht
  rw [show 19+2^143*v=n+7 by unfold n; omega] at hn
  apply hn (n+6) (by omega) (by omega)
  rw [marcas (by omega : n+6≤n+7),show n+7-(n+6)=1 by omega]
  exact ht

#print axioms todos
#print axioms recuento
#print axioms reales
#print axioms por_anteriores
#print axioms quitar_doce
end Extensiones
