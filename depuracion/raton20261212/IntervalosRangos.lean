/- Los errores de ordinal pueden agruparse en intervalos arbitrarios. -/
import TamanoMitades
namespace Camaleonas
open Salidas TresUnos CadenaDeCortes

/-- Se leen t marcas. Fuera de m intervalos disjuntos de longitud total L son iguales. -/
inductive Cubre (x y : Nat) : Nat → Nat → Nat → Prop
  | inicio : Cubre x y 0 0 0
  | igual {t m L} : Cubre x y t m L → marca t x=marca t y → Cubre x y (t+1) m L
  | tramo {t m L l} : Cubre x y t m L → 0<l → Cubre x y (t+l) (m+1) (L+l)

theorem numero_errores {x y t m L : Nat} (hc : Cubre x y t m L) : diferencias t x y≤L := by
  induction hc with
  | inicio => exact Nat.zero_le _
  | igual _ hh ih => rw [diferencias,if_pos hh,Nat.add_zero]; exact ih
  | @tramo t m L l _ _ ih =>
    suffices ∀ i, diferencias (t+i) x y ≤ L+i from this l
    intro i
    induction i with
    | zero => exact ih
    | succ i hijo => rw [←Nat.add_assoc,diferencias]; split <;> omega

def resto (t l x : Nat) :=
  2^l*iterar (t+l) x - 3^(peso l (iterar t x))*iterar t x

def bloque (h t l x : Nat) : Termino := ⟨t,h-peso (t+l) x,resto t l x⟩

theorem coste_bloque (h t l x : Nat) :
    factor (bloque h t l x)≤3^l ∧ factor (opuesta (bloque h t l x))≤3^l := by
  have := (Dirigir.producto l (iterar t x)).2
  have : 0<3^l := Nat.pow_pos (by decide)
  simp [factor,opuesta,bloque,resto,sumar]; omega

theorem identidad_bloque {h t l : Nat} (ht : t+l≤h) (x : Nat) :
    2^t * (3^(h-peso t x)*iterar t x) +
      2^t * 3^(h-peso (t+l) x)*resto t l x =
    2^(t+l) * (3^(h-peso (t+l) x)*iterar (t+l) x) := by
  have hw := Dirigir.peso_le (t+l) x
  have hp := InicioTernario.peso_suma t l x
  have he : 3^(h-peso t x)*iterar t x =
      3^(h-peso (t+l) x)*(3^(peso l (iterar t x))*iterar t x) := by
    rw [←Nat.mul_assoc,←Nat.pow_add,show h-peso (t+l) x+peso l (iterar t x)=h-peso t x by omega]
  have hr := (Dirigir.producto l (iterar t x)).1
  rw [←sumar] at hr
  rw [he,Nat.mul_assoc (2^t) (3^(h-peso (t+l) x)) (resto t l x),←Nat.mul_add,
      ←Nat.mul_add,resto,Nat.add_sub_of_le hr,Nat.pow_add]
  ac_rfl

theorem evolucion_bloque {h t l : Nat} (ht : t+l≤h) (x y : Nat) :
    saldo h t x y + valor (bloque h t l x) + valor (opuesta (bloque h t l y)) =
      saldo h (t+l) x y := by
  have hx := congrArg (fun n : Nat => (n:Int)) (identidad_bloque ht x)
  have hy := congrArg (fun n : Nat => (n:Int)) (identidad_bloque ht y)
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,show ((2:Nat):Int)=2 by rfl,show ((3:Nat):Int)=3 by rfl] at hx hy
  simp only [saldo,valor,opuesta,bloque,Int.natCast_mul,Int.natCast_pow,show ((3:Nat):Int)=3 by rfl,Int.mul_neg,Int.mul_sub]
  omega

def Acumula (h t m L x y : Nat) (xs : List Termino) :=
  Cadena xs t ∧ suma xs=saldo h t x y ∧ precio xs≤brecha x y*3^(2*L) ∧
  xs.length=1+2*m ∧ ∀ z ∈ xs, z.t≤h ∧ z.q≤h

theorem extender {h t l m L x y : Nat} {xs : List Termino} {u v : Termino}
    (ht : t+l≤h) (hd : Distintas h x y) (hr : Acumula h t m L x y xs)
    (hu : u.t=t) (hv : v.t=t) (ha : u.q≤h) (hb : v.q≤h)
    (hf : factor u≤3^l) (hg : factor v≤3^l)
    (hn : suma xs+valor u≠0)
    (he : suma xs+valor u+valor v=saldo h (t+l) x y) :
    Acumula h (t+l) (m+1) (L+l) x y (xs++[u]++[v]) := by
  obtain ⟨hc,hs,hp,hl,hcota⟩ := hr
  obtain ⟨h₁,h₂⟩ := anexar_corte ht hd hc hs hu hv hn he
  refine ⟨h₁,h₂,?_,?_,?_⟩
  · have hm := Nat.mul_le_mul (Nat.mul_le_mul hp hf) hg
    rw [Nat.mul_add,show 2*l=l+l by omega,Nat.pow_add 3 (2*L),Nat.pow_add 3 l,
        ←Nat.mul_assoc,←Nat.mul_assoc]
    simpa [precio,List.prod_append,Nat.mul_assoc] using hm
  · simp only [List.length_append,List.length_singleton,hl]; omega
  · intro z hz
    simp only [List.mem_append,List.mem_singleton] at hz
    rcases hz with (hz|rfl)|rfl
    · exact hcota z hz
    · omega
    · omega

theorem expresar_intervalos {h t m L x y : Nat} (hd : Distintas h x y)
    (hc : Cubre x y t m L) (ht : t≤h) : ∃ xs, Acumula h t m L x y xs := by
  induction hc with
  | inicio =>
    obtain ⟨hc,hs,hp,hl,hz⟩ := inicial hd
    exact ⟨_,hc,hs,by rw [hp]; simp,hl,hz⟩
  | @igual t m L _ hm ih =>
    obtain ⟨xs,hc,hs,hp,hl,hz⟩ := ih (by omega)
    have hs' : suma xs=saldo h (t+1) x y := by
      rw [evolucion ht,iguales hm,Int.sub_self,Int.mul_zero,Int.add_zero,hs]
    exact ⟨xs,⟨enlace_saldo ht hd hs',hc.2⟩,hs',hp,hl,hz⟩
  | @tramo t m L l _ _ ih =>
    obtain ⟨xs,hr⟩ := ih (by omega)
    let u := bloque h t l x
    let v := opuesta (bloque h t l y)
    have ha : u.q≤h := Nat.sub_le _ _
    have hb : v.q≤h := Nat.sub_le _ _
    have hf := (coste_bloque h t l x).1
    have hg := (coste_bloque h t l y).2
    have he : suma xs+valor u+valor v=saldo h (t+l) x y := by
      rw [hr.2.1]; exact evolucion_bloque ht x y
    have hn : suma xs≠0 := by rw [hr.2.1]; exact saldo_no_nulo (by omega) hd
    by_cases hz : suma xs+valor u=0
    · have h₁ : 0≤valor u := Int.mul_nonneg (Int.mul_nonneg
        (Int.pow_nonneg (by decide)) (Int.pow_nonneg (by decide))) (Int.natCast_nonneg _)
      have h₂ : valor v≤0 := by
        unfold valor v opuesta bloque
        rw [Int.mul_neg]
        exact Int.neg_nonpos_of_nonneg (Int.mul_nonneg (Int.mul_nonneg
          (Int.pow_nonneg (by decide)) (Int.pow_nonneg (by decide))) (Int.natCast_nonneg _))
      exact ⟨_,extender (u:=v) (v:=u) ht hd hr rfl rfl hb ha hg hf (by omega) (by omega)⟩
    exact ⟨_,extender (u:=u) (v:=v) ht hd hr rfl rfl ha hb hf hg hz he⟩

#print axioms numero_errores
#print axioms evolucion_bloque
#print axioms expresar_intervalos
end Camaleonas
