import CodexBPrimerTrito

/- Codex B · Al primer nivel ternario todos los socios afines
   uniformes que mejoran siquiera una fila son la misma recta.
   El elegido mejora a la vez el término inicial y la pendiente. -/
namespace CodexBSocioUnico
open Salidas Reinicios CodexBCotasCadena CodexBPrefijoCadena CodexBOptimoCadena
open CodexBPadresCadena CodexBCuotaCadena CodexBExcesoPar CodexBPrimerTrito
open CodexBReduccionClasica CodexBTarjeta CodexBMenorAfin
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {x y z B d c h n : ℕ}

def Mejora (x h y B : ℕ) := 0<B ∧ Clasica y B x (ancho h) ∧
  ∃ n, y+B*n<x+ancho h*n

theorem inicio (a : x%589824∈QuinceMenos.pendientes)
    (v : c=coste (x%589824) 16) (s : h≤cuota c)
    (b : 0<B) (g : Clasica y B x (ancho h)) (l : y<x) :
    h=cuota c ∧ Principal x 16 c y ∧ B=2^(16+c+delta c) := by
  obtain ⟨d,t,p,rfl⟩ := (precio b).mp g
  have f := regla a le_rfl v
  have u : 0<y := by
    by_contra! z
    have r := CodexBCuatroImpares.corte a l t
    have k (i : ℕ) : peso i 0=0 := by
      induction i with
      | zero => rw [peso]
      | succ i ih => rw [peso,show T 0=0 by rw [T];rfl,ih]
    rw [Nat.eq_zero_of_le_zero z,k] at r
    omega
  have w : Visita x 16 y d := ⟨u,l,t⟩
  have i := (minimos f w).1
  unfold delta at i
  have e : h=cuota c := by omega
  obtain ⟨m,k⟩ := (rigida f).mp ⟨w,by unfold delta;omega⟩
  exact ⟨e,m,by rw [show peso 16 x+2+h-peso d y=0 by omega,pow_zero,mul_one,k]⟩

theorem construye (a : x%589824∈QuinceMenos.pendientes) (v : c=coste (x%589824) 16)
    (p : Principal x 16 c y) :
    Clasica y (2^(16+c+delta c)) x (ancho (cuota c)) ∧
    0<y ∧ y<x ∧ 2^(16+c+delta c)<ancho (cuota c) := by
  have f := regla a le_rfl v
  have t := principal f p
  have e := cuentas t
  refine ⟨(precio (by positivity)).mpr ⟨_,t.1.2.2,?_,?_⟩,t.1.1,t.1.2.1,(escala_exacta f.rango).1⟩
  · unfold delta at e ⊢;omega
  rw [show peso 16 x+2+cuota c-peso (16+c+delta c) y=0 by unfold delta at e ⊢;omega,
      pow_zero,mul_one]

theorem exacto (a : x%589824∈QuinceMenos.pendientes)
    (v : c=coste (x%589824) 16) (s : h≤cuota c) :
    Mejora x h y B ↔ h=cuota c ∧ Principal x 16 c y ∧ B=2^(16+c+delta c) := by
  constructor
  · rintro ⟨b,g,n,l⟩
    by_cases u : y<x
    · exact inicio a v s b g u
    have k : B<ancho h := by
      by_contra! t
      exact l.not_ge (Nat.add_le_add (by omega) (Nat.mul_le_mul_right n t))
    exact (menor_paso a v s b g k.le).resolve_left (fun p=>k.ne p.2)
  rintro ⟨rfl,p,rfl⟩
  obtain ⟨t,_,u,_⟩ := construye a v p
  exact ⟨by positivity,t,0,by simpa using u⟩

theorem antes (a : x%589824∈QuinceMenos.pendientes)
    (v : c=coste (x%589824) 16) (l : h<cuota c) : Base x (ancho h) := by
  intro y B b g
  constructor
  · exact le_of_not_gt fun u=>l.ne (inicio a v l.le b g u).1
  by_contra! k
  exact l.ne (((menor_paso a v l.le b g k.le).resolve_left (fun p=>k.ne p.2)).1)

theorem nivel (a : x%589824∈QuinceMenos.pendientes)
    (v : c=coste (x%589824) 16) :
    Base x (ancho (cuota c)) ↔ ¬∃ y, Principal x 16 c y := by
  constructor
  · rintro h ⟨y,p⟩
    obtain ⟨g,_,l,_⟩ := construye a v p
    exact l.not_ge (h _ _ (by positivity) g).1
  intro t y B b g
  constructor
  · exact le_of_not_gt fun l=>t ⟨_,(inicio a v le_rfl b g l).2.1⟩
  by_contra! k
  exact t ⟨_,((menor_paso a v le_rfl b g k.le).resolve_left (fun p=>k.ne p.2)).2.1⟩

theorem unica (a : x%589824∈QuinceMenos.pendientes)
    (v : c=coste (x%589824) 16) (s : h≤cuota c) (m : Mejora x h y B) :
    (∀ z D, Mejora x h z D → z=y ∧ D=B) ∧
    (∀ n, CodexBCincoDescartes.Descarta (x+ancho h*n) (y+B*n)) := by
  obtain ⟨rfl,p,rfl⟩ := (exacto a v s).mp m
  obtain ⟨g,t,l,u⟩ := construye a v p
  refine ⟨?_,descarta g t l u.le⟩
  intro z D w
  obtain ⟨_,e,f⟩ := (exacto a v le_rfl).mp w
  exact ⟨unico (regla a le_rfl v) e p,f⟩

end CodexBSocioUnico
#print axioms CodexBSocioUnico.inicio
#print axioms CodexBSocioUnico.construye
#print axioms CodexBSocioUnico.exacto
#print axioms CodexBSocioUnico.antes
#print axioms CodexBSocioUnico.nivel
#print axioms CodexBSocioUnico.unica
