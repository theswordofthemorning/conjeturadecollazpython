import CodexBOrdenarImpares

/- Codex B · Criterio necesario y suficiente para el peso K.
   La lista de sumas no necesita distinguir todos los prefijos.
   Basta el prefijo con el máximo número posible de impares. -/
namespace CodexBSuficienciaDeLasSumas
open Salidas (T iterar sumar)
open Reinicios (alzar peso)
open CodexBImagenExacta (imagen destinos)
open CodexBSemillaDeProgresion (B C Semilla inicio cota replica)
open CodexBSumasDeImpares (Forma Cubre eleva)
open CodexBOrdenarImpares (Realiza ordena)
open CodexBPesoNecesario (Estable Pleno minimo necesita)
attribute [local irreducible] T iterar peso
variable {K M d h q N r t a L z x p A S : ℕ}
set_option maxHeartbeats 1600000

theorem construye (b : Semilla a M h q d p A) (k : p+r=K) (u : z%3≠0)
    (t : Realiza r S L) (e : 3^r*A+S ≡ 2^L*z [MOD C K h q])
    (g : 3^r*A+S≤2^L*z) : z∈imagen a M (d+L) K := by
  obtain ⟨n,f⟩ := (Nat.modEq_iff_dvd' g).mp e
  obtain ⟨y,v,w,c,_,_⟩ := replica b n
  have j : 3^r*C p h q=C K h q := by
    unfold C;rw [←mul_assoc,←pow_add,show r+(p+h)=K+h by omega]
  have l : 3^r*(A+C p h q*n)+S=2^L*z := by
    rw [mul_add,←mul_assoc (3^r),j];omega
  obtain ⟨h₁,h₂⟩ := t L le_rfl _ _ l
  have m : iterar (d+L) y=z := by rw [sumar,w,h₁]
  exact ⟨y,CodexBImagenExacta.positivo u m,v,by rw [Cota.sumaPeso,c,w,h₂,k],m⟩

theorem resta (k : p+r=K) (f : A<C p h q) (u : z%3≠0)
    (g : C K h q≤2^L) (v : 0<r) :
    3^r*A<C K h q ∧ (2^L*z-3^r*A)%3≠0 ∧ 3^r*A≤2^L*z := by
  have t : 3^r*A<C K h q := by
    have m := Nat.mul_lt_mul_of_pos_left f (by positivity : 0<3^r)
    unfold C at *
    rwa [←mul_assoc,←pow_add,show r+(p+h)=K+h by omega] at m
  have j := (t.le.trans g).trans (Nat.le_mul_of_pos_right _ (by omega : 0<z))
  refine ⟨t,?_,j⟩
  have c := CodexBPasoTernario.unidad z u L
  obtain ⟨b,y⟩ := show 3∣3^r*A from dvd_mul_of_dvd_left (dvd_pow_self _ v.ne') _
  rw [y] at j ⊢
  omega

theorem suficiente (l : 0<q) (o : Nat.Coprime 2 q) (g : d<K)
    (t : Cubre (K-d) (C K h q)) (n : K*(C K h q).totient≤L)
    (b : C K h q+3^K*2^(K*(C K h q).totient)≤2^L) :
    Pleno (B d h q) K (d+L) := by
  intro a f
  ext z
  constructor
  · rintro ⟨x,u,_,e,rfl⟩
    exact CodexBTodosLosResiduos.necesario u (by rw [e];omega)
  intro u
  let p := peso d a
  let r := K-p
  have y : p≤d := CodexBTrazo.cota _ _
  have w : p+r=K := by unfold r;omega
  have m : 0<C K h q := by unfold C;positivity
  have c : Nat.Coprime 2 (C K h q) :=
    ((by decide : Nat.Coprime 2 3).pow_right _).mul_right o
  have a₁ := inicio f
  obtain ⟨t₁,t₂,t₃⟩ := resta w (cota a₁) (show z%3≠0 from u)
    ((Nat.le_add_right _ _).trans b) (by omega)
  obtain ⟨D,r₁,r₂⟩ := eleva m (by omega) t (show K-d≤r by omega) _ t₂
  obtain ⟨S,S₁,S₂,S₃⟩ := ordena m c r₁
  have k := Nat.mul_le_mul_right (C K h q).totient (show r≤K by omega)
  refine construye a₁ w u (S:=S) (fun _ v=>S₃ _ (k.trans (n.trans v))) ?_ ?_
  · have m := (S₁.trans r₂).add_left (3^r*iterar d a)
    rwa [Nat.add_sub_of_le t₃] at m
  have v := S₂.trans_le (Nat.mul_le_mul
    (Nat.pow_le_pow_right (by decide) (show r≤K by omega))
    (Nat.pow_le_pow_right (by decide) k))
  exact (Nat.add_le_add t₁.le v.le).trans (b.trans
    (Nat.le_mul_of_pos_right _ (show 0<z by have : z%3≠0 := u;omega)))

theorem criterio (l : 0<q) (o : Nat.Coprime 2 q) (p : 0<K) :
    Estable (B d h q) K ↔ d<K ∧ Cubre (K-d) (C K h q) := by
  constructor
  · rintro ⟨N,t⟩
    have b := t (d+N) (Nat.le_add_left _ _)
    exact ⟨minimo b l p,necesita b l o p⟩
  rintro ⟨g,t⟩
  let u := K*(C K h q).totient
  let E := C K h q+3^K*2^u
  refine ⟨d+(u+E),?_⟩
  intro N e
  have h₁ : u≤N-d := by omega
  have h₂ : E≤2^(N-d) := (show E≤N-d by omega).trans (Nat.lt_pow_self (by decide)).le
  rw [show N=d+(N-d) by omega]
  exact suficiente l o g t h₁ h₂

theorem binario_ternario (d h : ℕ) (p : 0<K) :
    Estable (2^d*3^h) K ↔ d<K := by
  rw [show 2^d*3^h=B d h 1 by unfold B;ring,criterio (by decide) (by decide) p,
    and_iff_left_of_imp]
  intro g
  refine eleva (by unfold C;positivity) (show 0<1 by decide) ?_ (by omega)
  intro z u
  obtain ⟨j,_,e⟩ := CodexBVentanaTernaria.potencia u (K+h-1)
  rw [Nat.sub_add_cancel (by omega : 1≤K+h)] at e
  exact ⟨_,Forma.paso Forma.cero j,by simpa [C] using e⟩

theorem laboratorio (p : 0<K) : Estable 589824 K ↔ 17≤K :=
  binario_ternario 16 2 p

end CodexBSuficienciaDeLasSumas
#print axioms CodexBSuficienciaDeLasSumas.construye
#print axioms CodexBSuficienciaDeLasSumas.resta
#print axioms CodexBSuficienciaDeLasSumas.suficiente
#print axioms CodexBSuficienciaDeLasSumas.criterio
#print axioms CodexBSuficienciaDeLasSumas.binario_ternario
#print axioms CodexBSuficienciaDeLasSumas.laboratorio
