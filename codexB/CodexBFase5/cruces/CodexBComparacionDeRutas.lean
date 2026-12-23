import CodexBInversionLocal
import CodexBDosBloquesEnUnaV

/- Codex B · Comparar dos ramas respecto del mismo centro.
   Una inversión entre viajeros lejanos da una cota sobre el nombre
   del centro, aunque no se haya leído ningún valor absoluto. -/
namespace CodexBComparacionDeRutas
open Salidas (iterar)
open Reinicios (peso)
open Real
open CodexBCosteDelUno (angulo altura)
open CodexBOrdenDelMapa (paso limite separados)
open CodexBCartografia (Coordenadas anota marca Ruta ventana tope)
open CodexBBolaDeLaCarta (Vista Bola)
attribute [local irreducible] Salidas.T iterar peso QuinceMenos.pendientes
variable {x X a b i j n m D R S : ℕ} {u v : Coordenadas}
set_option maxHeartbeats 2600000

noncomputable def valor (u : Coordenadas) : ℝ := u.1*log 2-u.2*log 3

def Inversion (R x : ℕ) := ∃ a b n m u v, a<b ∧ n≤R ∧ m≤R ∧
  Ruta (ventana 45) a x n u ∧ Ruta (ventana 45) b x m v ∧ valor v<valor u

theorem suma (u v : Coordenadas) : valor (u+v)=valor u+valor v := by
  simp only [valor,Prod.fst_add,Prod.snd_add,Int.cast_add];ring

theorem mide (h : anota a i b j u) : valor u=altura i a-altura j b := by
  rw [←h.2,valor,altura,altura,angulo,angulo]
  simp only [marca,Prod.fst_sub,Prod.snd_sub,Int.cast_sub,Int.cast_natCast]
  ring

theorem formula (f : anota a j x i u) (p : i≤D) (q : j≤D) :
    log (paso D x i j a)=log ((6:ℝ)^D)+valor u := by
  rw [CodexBOrdenPorSuelo.formula p q,mide f]
  ring

theorem acota (z : Inversion R x) : x<limite (R*45) := by
  obtain ⟨a,b,n,m,u,v,l,p,q,A,B,f⟩ := z
  obtain ⟨j,t,i,r,g⟩ := tope A
  obtain ⟨k,s,h,w,e⟩ := tope B
  have P : n*45≤R*45 := by omega
  have Q : m*45≤R*45 := by omega
  have L : paso (R*45) x h k b < paso (R*45) x i j a := by
    by_contra! z
    have v := log_le_log (show (0:ℝ)<paso (R*45) x i j a by
      unfold paso CodexBTrasladaCita.factor;positivity)
      (show (paso (R*45) x i j a:ℝ)≤paso (R*45) x h k b by exact_mod_cast z)
    rw [formula g (r.trans P) (t.trans P),formula e (w.trans Q) (s.trans Q)] at v
    linarith
  exact lt_of_not_ge (fun c=>l.not_ge (separados c (w.trans Q) (s.trans Q) e.1
    (r.trans P) (t.trans P) g.1 L).le)

theorem pasa {F : ℕ → ℕ → Prop} (h : Vista S x X F) (p : R≤S)
    (z : Inversion R x) : Inversion R X := by
  obtain ⟨a,b,n,m,u,v,l,y,d,A,B,f⟩ := z
  obtain ⟨A₁,s⟩ := (h.izquierda a).mp ⟨_,y.trans p,_,A⟩
  obtain ⟨B₁,t⟩ := (h.izquierda b).mp ⟨_,d.trans p,_,B⟩
  have r : A₁<B₁ := lt_of_not_ge (fun e=>l.not_ge ((h.orden t s).mpr e))
  exact ⟨_,_,_,_,_,_,r,y,d,(h.rutas s _ (y.trans p) _).mp A,
    (h.rutas t _ (d.trans p) _).mp B,f⟩

end CodexBComparacionDeRutas
#print axioms CodexBComparacionDeRutas.mide
#print axioms CodexBComparacionDeRutas.formula
#print axioms CodexBComparacionDeRutas.acota
#print axioms CodexBComparacionDeRutas.pasa
