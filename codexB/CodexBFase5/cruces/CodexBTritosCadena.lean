import CodexBSocioUnico

/- Codex B · Cada origen óptimo da exactamente un resto tras
   fijar cuantos bits se desee. Se añade un trito por cada
   inversa impar pedida. Distintos orígenes dan restos disjuntos. -/
namespace CodexBTritosCadena
open Salidas Reinicios CodexBCotasCadena CodexBDatosCadena CodexBPrefijoCadena
open CodexBOptimoCadena CodexBPadresCadena CodexBCuotaCadena CodexBExcesoPar
open CodexBCadenaAguda CodexBAlzaCadena
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r j c u v t x y d q : ℕ}

def Toca (u c q t : ℕ) := 3^(cuota c+q)∣u+2^(18+c)*t+1

theorem resto (M a b : ℕ) (p : 1<M) (g : M.Coprime b) :
    ∃ s<M, ∀ t, M∣a+b*t ↔ t%M=s := by
  obtain ⟨m,_,h⟩ := Nat.exists_mul_mod_eq_one_of_coprime g.symm p
  let n := m*((M-1)*a)
  have e : b*m≡1 [MOD M] := by rw [Nat.ModEq,h,Nat.mod_eq_of_lt p]
  have f : a+b*n≡0 [MOD M] := by
    unfold n
    rw [←mul_assoc]
    apply Nat.ModEq.trans ((e.mul_right ((M-1)*a)).add_left a)
    rw [one_mul,←one_add_mul,show 1+(M-1)=M by omega,Nat.modEq_zero_iff_dvd]
    exact dvd_mul_right _ _
  refine ⟨n%M,Nat.mod_lt _ (by omega),fun t=>?_⟩
  rw [←Nat.modEq_zero_iff_dvd]
  exact ⟨fun h=>Nat.ModEq.cancel_left_of_coprime g (Nat.ModEq.add_left_cancel' a (h.trans f.symm)),
    fun h=>(((show t≡n [MOD M] from h).mul_left b).add_left a).trans f⟩

theorem unico_resto (u c q b k : ℕ) :
    ∃ s<3^(cuota c+q), ∀ n, Toca u c q (b+2^k*n) ↔ n%3^(cuota c+q)=s := by
  have l : 1<3^(cuota c+q) :=
    one_lt_pow₀ (by decide : 1<(3:ℕ)) (by have := dos c;omega)
  obtain ⟨s,v,f⟩ := resto _ (u+2^(18+c)*b+1) _ l
    (Nat.Coprime.pow (cuota c+q) (18+c+k) (by decide : Nat.Coprime 3 2))
  exact ⟨s,v,fun n=>by
    rw [←f,Toca,show u+2^(18+c)*(b+2^k*n)+1=u+2^(18+c)*b+1+2^(18+c+k)*n by rw [pow_add];ring]⟩

theorem disjuntos (g : fila r=true) (l : j≤16) (e : c=coste r j)
    (a : Origen r j c u) (b : Origen r j c v) (h : Toca u c q t) (s : Toca v c q t) :
    u=v := by
  rw [e] at a b h s
  have d : 9∣3^(cuota (coste r j)+q) := Nat.pow_dvd_pow 3
    (show 2≤cuota (coste r j)+q from (dos _).trans (Nat.le_add_right _ _))
  have w := CodexBAlzaCadena.unica
    (CodexBAlzaCadena.sube l g ((doble l _ t _ _).mpr a))
    (CodexBAlzaCadena.sube l g ((doble l _ t _ _).mpr b)) (dvd_trans d h) (dvd_trans d s)
  exact Nat.add_right_cancel w

theorem mod_padre (r t : ℕ) (l : r<589824) : (r+589824*t)%589824=r := by
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l]

theorem codigo (a : r∈QuinceMenos.pendientes) (b : r<589824) (l : j≤16)
    (e : c=coste r j) :
    (∃ y, Empata (r+589824*t) j c y (j+c+delta c+q)) ↔
      ∃ u, Origen r j c u ∧ Toca u c q t := by
  have m := mod_padre r t b
  have v := regla (x:=r+589824*t) (by rwa [m]) l (c:=c) (by rwa [m])
  constructor
  · rintro ⟨y,p⟩
    obtain ⟨z,i,⟨w,f,s⟩,h,k⟩ := (cadena v).mp p
    obtain ⟨u,rfl,d⟩ := reduce l f
    rw [←Nat.add_left_cancel k] at h
    exact ⟨u,d,(posibles _ _).mp ⟨y,pega s h⟩⟩
  rintro ⟨u,g,f⟩
  obtain ⟨y,h⟩ := (posibles _ _).mpr f
  obtain ⟨z,p,w⟩ := divide h
  exact ⟨y,CodexBOptimoCadena.sube v ⟨_,(doble l r t c u).mpr g,p⟩ w⟩

theorem hay (a : r∈QuinceMenos.pendientes) (b : r<589824) (l : j≤16)
    (p : 0<j ∨ r%3≠0) (e : c=coste r j) (k b₀ q : ℕ) :
    ∃ s<3^(cuota c+q), ∀ n, ∃ y, Empata (r+589824*(b₀+2^k*(s+3^(cuota c+q)*n)))
      j c y (j+c+delta c+q) := by
  obtain ⟨u,d⟩ := uno (List.all_eq_true.mp CodexBLotesCadena.todos _ a) l p
  rw [←e] at d
  obtain ⟨s,v,f⟩ := unico_resto u c q b₀ k
  refine ⟨s,v,fun n=>(codigo a b l e).mpr ⟨u,d,(f _).mpr ?_⟩⟩
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt v]

end CodexBTritosCadena
#print axioms CodexBTritosCadena.resto
#print axioms CodexBTritosCadena.unico_resto
#print axioms CodexBTritosCadena.disjuntos
#print axioms CodexBTritosCadena.codigo
#print axioms CodexBTritosCadena.hay
