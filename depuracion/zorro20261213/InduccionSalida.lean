/- En s+2 se sustituyen las consultas por las metas de cada rama. -/
import FamiliasSalida
import InduccionRacha
namespace InduccionSalida
open Salidas TresUnos RachaDerecha RaicesGrafo InduccionAisladas InduccionTresClases
open FechasDerecha DosTrasRacha RamasSalida FamiliasSalida MetasSalida InduccionRacha FalloMenor

def Posible (k A s F j : Nat) :=
    (F%4=1 ∧ 0<s ∧ (s+13<j ∨ (s+13=j ∧ Once k A))) ∨
    (F%4=3 ∧ (s+19<j ∨ (s+19=j ∧ Diecisiete k A)))

def Prueba (k H A s F i : Nat) :=
    if i=s+2 then
      ∃ j, j≤H ∧ Posible k A s F j ∧
        ((j≤24 ∧ Criterio k A s F j) ∨ (24<j ∧ Otro k A s j))
    else LlegaEn k H A i

def Buscar (k H s F : Nat) := ∃ A i, Sitio k A ∧ i≤H ∧ Fecha k H s i ∧
    iterar i (81*k+20)%3=2 ∧ Prueba k H A s F i

theorem racha {k s F : Nat} (e : Rama k s F) : Racha k s := by
  obtain ⟨v,h,o,_⟩ := e
  exact ⟨v,h,o⟩

theorem buscar {k s F H : Nat} (g : 0<k) (e : Rama k s F) (r : k%32≠19) :
    Revisar k H s ↔ Buscar k H s F := by
  constructor
  · rintro ⟨A,i,a,l,_,_,p⟩
    obtain ⟨m,b,q,f⟩ := minimo (P:=LlegaEn k H A) p
    refine ⟨A,m,a,by omega,fecha g (racha e) a q f,residuo a q f,?_⟩
    unfold Prueba
    split
    · next eq =>
        subst m
        obtain ⟨j,t,y⟩ := q
        have w : Otro k A s j := ⟨a,y,fun _ h => f (s+1) (by omega) ⟨j-1,by omega,h⟩⟩
        have h : 0<j := by
          cases j with
          | zero => exact False.elim (r (directo g e w).2.2.1)
          | succ j => omega
        refine ⟨j,t,umbrales g e w h,?_⟩
        by_cases u : j≤24
        · exact Or.inl ⟨u,(equivale g e r u).mp w⟩
        exact Or.inr ⟨by omega,w⟩
    exact q
  rintro ⟨A,i,a,l,y,b,p⟩
  refine ⟨A,i,a,l,y,b,?_⟩
  unfold Prueba at p
  split at p
  · next eq =>
      subst i
      rcases p with ⟨j,u,_,⟨_,c⟩|⟨_,c⟩⟩
      · exact ⟨j,u,(vuelve e c).2.1⟩
      exact ⟨j,u,c.2.1⟩
  exact p

theorem sin_consulta {k s F H : Nat} (g : 0<k) (e : Rama k s F)
    (r : k%32=19) (h : 5≤H) : Revisar k H s := by
  obtain ⟨rfl,_⟩ := (tres_racha e).mp r
  have w := (directo_iff (A:=81*(27*(k/32)+16)+20) g e).mpr ⟨r,rfl⟩
  refine ⟨_,5,w.1,h,Or.inr (Or.inl (by decide)),?_,0,by omega,w.2.1⟩
  rw [← w.2.1]
  exact (PredecesorSalida.sitio w.1).2

def Pendiente (k H s F : Nat) :=
    k%27≠12 → k%32≠19 → Apoyo k H (9*k+2) → ¬Buscar k H s F → ¬Corte k H → Bien k

theorem conservar {k s F H : Nat} (g : 0<k) (e : Rama k s F) (h : 5≤H) :
    Obligacion k H s ↔ Pendiente k H s F := by
  constructor
  · intro p z r a t
    exact p z a (fun q => t ((buscar g e r).mp q))
  intro p z a t
  have r : k%32≠19 := fun l => t (sin_consulta g e l h)
  exact p z r a (fun q => t ((buscar g e r).mpr q))

theorem reduccion : UnaClase.Todas ↔ ∀ k, 0<k → ∀ s F, Rama k s F →
    Pendiente k (plazo k) s F ∧ (Candidato k → Izquierda k (plazo k)) := by
  have p (k : Nat) : 5≤plazo k := by
    unfold plazo altura
    have := Nat.le_max_left 20 k.log2
    omega
  rw [InduccionRacha.reduccion]
  constructor
  · intro u k g s F e
    have w := u k g s (racha e)
    exact ⟨(conservar g e (p k)).mp w.1,w.2⟩
  rintro u k g s ⟨v,h,o⟩
  have e : Rama k s (3^s*v) := ⟨v,h,o,rfl⟩
  have w := u k g s _ e
  exact ⟨(conservar g e (p k)).mpr w.1,w.2⟩

#print axioms buscar
#print axioms sin_consulta
#print axioms conservar
#print axioms reduccion
end InduccionSalida
