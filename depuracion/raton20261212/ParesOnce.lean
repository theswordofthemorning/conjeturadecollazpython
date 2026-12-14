/- Dos pares de bloques, de pesos diferentes, que conservan la misma fracción 4/11. -/
import TransporteRacional
namespace Camaleonas
open Salidas TresUnos

def parOnce : Bool → Bool → Palabra
  | true,true   => [false,false,false,true,true,false]
  | true,false  => [false,false,true,true,false,false]
  | false,true  => [true,true,true,false]
  | false,false => [true,true,false,true]

theorem dos_pares (d : Bool) : Traslada 11 4 4 (parOnce d true) (parOnce d false) := by
  cases d <;> decide +kernel

def lado (s : Bool) : Palabra → Palabra
  | [] => []
  | d::ds => parOnce d s ++ lado s ds

theorem todos_los_ordenes (ds : Palabra) : Traslada 11 4 4 (lado true ds) (lado false ds) := by
  induction ds with
  | nil => decide
  | cons d ds ih => exact unir_traslados (dos_pares d) ih

theorem medidas_lado (s : Bool) (ds : Palabra) :
    (lado s ds).length=6*ds.count true+4*ds.count false ∧
    (lado s ds).count true=2*ds.count true+3*ds.count false := by
  induction ds with
  | nil => simp [lado]
  | cons d ds ih =>
    obtain ⟨hl,hp⟩ := ih
    rw [lado,List.length_append,List.count_append,hl,hp]
    cases d <;> cases s <;> simp [parOnce] <;> omega

def cantA (h p : Nat) := (3*h-4*p)/10
def cantB (h p : Nat) := (3*p-h)/5

theorem ajustar_fila {u q k : Nat} (hf : FilaDePeso u q) (hk : 0<k) :
    let h := u*k/2
    let p := q*k/2
    let a := cantA h p
    let b := cantB h p
    0<a ∧ 0<b ∧ 6*a+4*b≤h ∧ h≤6*a+4*b+9 ∧
    2*a+3*b≤p ∧ p-(2*a+3*b)≤h-(6*a+4*b) ∧ q*k=2*p := by
  dsimp only [cantA,cantB]
  rcases hf with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega

def completarLado (s : Bool) (h p : Nat) (ds : Palabra) :=
  let w := lado s ds
  let r := p-w.count true
  w ++ List.replicate r true ++ List.replicate (h-w.length-r) false

def dosMitades (j Q : Nat) (ds : Palabra) :=
  completarLado true (j/2) (Q/2) ds ++ completarLado false (j/2) (Q/2) ds ++
    List.replicate (j%2) false

def Ajustada (j Q : Nat) (ds : Palabra) :=
  ds.count true=cantA (j/2) (Q/2) ∧ ds.count false=cantB (j/2) (Q/2)

theorem datos_lado {u q k : Nat} {ds : Palabra} (hf : FilaDePeso u q) (hk : 0<k)
    (ha : Ajustada (u*k) (q*k) ds) (s : Bool) :
    let w := completarLado s (u*k/2) (q*k/2) ds
    w.length=u*k/2 ∧ w.count true=q*k/2 ∧
      (lado s ds).length≤u*k/2 ∧ u*k/2≤(lado s ds).length+9 := by
  have := ajustar_fila hf hk
  have := medidas_lado s ds
  unfold Ajustada at ha
  simp only [completarLado,List.length_append,List.length_replicate,List.count_append,
    List.count_replicate_self,List.count_replicate,show (false == true)=false by rfl,
    Bool.false_eq_true,↓reduceIte,Nat.add_zero]
  omega

theorem datos_mitades {u q k : Nat} {ds : Palabra} (hf : FilaDePeso u q) (hk : 0<k)
    (ha : Ajustada (u*k) (q*k) ds) :
    (dosMitades (u*k) (q*k) ds).length=u*k ∧
    (dosMitades (u*k) (q*k) ds).count true=q*k := by
  have := ajustar_fila hf hk
  have := datos_lado hf hk ha true
  have := datos_lado hf hk ha false
  simp only [dosMitades,List.length_append,List.length_replicate,List.count_append,
    List.count_replicate,show (false == true)=false by rfl,Bool.false_eq_true,↓reduceIte,Nat.add_zero]
  omega

theorem inicio_palabra {x j : Nat} {w z : Palabra} (hw : bits j x=w++z) :
    bits w.length x=w ∧ bits z.length (iterar w.length x)=z := by
  have ht := congrArg List.length hw
  rw [bits_largo,List.length_append] at ht
  rw [ht,separar] at hw
  exact List.append_inj hw (bits_largo _ _)

theorem primeras_parejas {u q k x : Nat} {ds : Palabra} (hf : FilaDePeso u q) (hk : 0<k)
    (ha : Ajustada (u*k) (q*k) ds) (hw : bits (u*k) x=dosMitades (u*k) (q*k) ds) :
    let l := (lado true ds).length
    bits l x=lado true ds ∧ bits l (iterar (u*k/2) x)=lado false ds := by
  unfold dosMitades at hw
  have h₁ := (inicio_palabra hw).1
  obtain ⟨h₂,h₃⟩ := inicio_palabra h₁
  rw [(datos_lado hf hk ha true).1] at h₃
  unfold completarLado at h₂ h₃
  rw [List.append_assoc] at h₂ h₃
  refine ⟨(inicio_palabra h₂).1,?_⟩
  rw [(todos_los_ordenes ds).1]
  exact (inicio_palabra h₃).1

theorem once_desde_uno {u q k x : Nat} {ds : Palabra} (hf : FilaDePeso u q) (hk : 0<k)
    (ha : Ajustada (u*k) (q*k) ds) (hx : 0<x) (hw : bits (u*k) x=dosMitades (u*k) (q*k) ds) :
    peso (u*k) x=q*k ∧ Racional (u*k) x ∧
    (2^u*q^q*(u-q)^(u-q))^k ≤ x*(u^u)^k := by
  have hp : peso (u*k) x=q*k := by rw [←(contar _ _).1,hw,(datos_mitades hf hk ha).2]
  obtain ⟨he,hu⟩ := primeras_parejas hf hk ha hw
  have ht := todos_los_ordenes ds
  have hv : Traslada 11 4 4 (bits (lado true ds).length x)
      (bits (lado true ds).length (iterar (u*k/2) x)) := by rw [he,hu]; exact ht
  have h₁ := (datos_lado hf hk ha true).2.2
  have h₂ : 224≤u*k/2 := by rcases hf with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega
  have hs := racional_por_palabras (r:=4) (by decide) (by decide) (by decide) (by decide)
    h₁.1 (by omega) hv
  exact ⟨hp,hs,fraccion_desde_uno hf hk hx hp hs⟩

theorem realizar_pares {u q k : Nat} {ds : Palabra} (hf : FilaDePeso u q) (hk : 0<k)
    (ha : Ajustada (u*k) (q*k) ds) (M : Nat) :
    ∃ x, M<x ∧ x%3≠0 ∧ bits (u*k) x=dosMitades (u*k) (q*k) ds := by
  obtain ⟨x,hx,hm,hw⟩ := levantar (dosMitades (u*k) (q*k) ds) M
  rw [(datos_mitades hf hk ha).1] at hw
  exact ⟨x,hx,hm,hw⟩

#print axioms dos_pares
#print axioms todos_los_ordenes
#print axioms ajustar_fila
#print axioms once_desde_uno
#print axioms realizar_pares
end Camaleonas
